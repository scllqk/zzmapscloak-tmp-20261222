#pragma GCC optimize("no-tree-loop-distribute-patterns")
/*
 * zz_maps_cloak.c — /proc/<pid>/maps 读侧等长改写 + __NR_mprotect before
 * 1) 4 个 needle 等长抹空格（show_map_vma / show_smap after，按读进程 tgid 过滤）
 * 2) __NR_mprotect before：记下 prot=7,len∈[0x400,0x500] 的页，
 *    同页 prot=5,len=0x1000 时 skip_origin=1; ret=0，其余全放行。
 * ctl0: -1 关闭（默认） / 0 所有读者 / <pid> 仅该 tgid
 */

#include <compiler.h>
#include <hook.h>
#include <kpmodule.h>
#include <kputils.h>
#include <ksyms.h>
#include <ktypes.h>
#include <asm/current.h>
#include <linux/printk.h>
#include <syscall.h>

KPM_NAME("zzmapscloak");
KPM_VERSION("1.0.16");
KPM_LICENSE("GPL v2");
KPM_AUTHOR("scllqk");
KPM_DESCRIPTION("equal-length maps needle rewrite + mprotect RWX guard");

typedef struct zz_seq_head {
    char *buf; unsigned long size; unsigned long from; unsigned long count;
} zz_seq_head_t;

/* 1）4 个 needle */
static const char *const needles[4] = {
    "frida-agent-64.so",  /* 17B */
    "re.frida.server",    /* 15B */
    "/data/local/",       /* 12B */
    "/data/adb/",         /* 10B */
};
static const unsigned int needle_lens[4] = { 17, 15, 12, 10 };

static int target_tgid = -1;
static int (*kf_task_pid_nr_ns)(void *, int, void *);
static void *kf_show_map_vma;
static void *kf_show_smap;

static const char *zz_find(const char *hay, unsigned long hlen,
                           const char *nd, unsigned int nlen)
{
    unsigned long i;
    if (nlen == 0 || hlen < nlen) return 0;
    for (i = 0; i + nlen <= hlen; i++) {
        unsigned int j;
        for (j = 0; j < nlen; j++) {
            if (hay[i + j] != nd[j]) break;
        }
        if (j == nlen) return hay + i;
    }
    return 0;
}

static int zz_parse_int(const char *s)
{
    int neg = 0, v = 0;
    if (s == 0) return -1;
    if (*s == '-') { neg = 1; s++; }
    while (*s >= '0' && *s <= '9') {
        v = v * 10 + (*s - '0');
        s++;
    }
    return neg ? -v : v;
}

static int is_target_reader(void)
{
    if (target_tgid < 0) return 0;
    if (target_tgid == 0) return 1;
    if (kf_task_pid_nr_ns == 0) return 0;
    return kf_task_pid_nr_ns((void *)current, 1, 0) == target_tgid;
}

/* 3）等长替换 */
static int zz_cloak_line(char *line, unsigned long len)
{
    int i;
    for (i = 0; i < 4; i++) {
        unsigned int nl = needle_lens[i];
        unsigned long pos = 0;
        while (pos + nl <= len) {
            const char *hit = zz_find(line + pos, len - pos, needles[i], nl);
            unsigned long off;
            unsigned int k;
            if (hit == 0) break;
            off = (unsigned long)(hit - line);
            for (k = 0; k < nl; k++) line[off + k] = ' ';   /* 等长空格 */
            pos = off + nl;
        }
    }
    return 0;
}

static void zz_cloak_range(char *buf, unsigned long start, unsigned long end)
{
    unsigned long p = start, lstart = start;
    if (buf == 0 || end <= start || end > 65536) return;
    for (; p < end; p++) {
        if (buf[p] == '\n') {
            zz_cloak_line(buf + lstart, p - lstart);
            lstart = p + 1;
        }
    }
    if (lstart < end) zz_cloak_line(buf + lstart, end - lstart);
}

/* 2）读侧 hook */
static void zz_before(hook_fargs2_t *args, void *udata)
{
    zz_seq_head_t *m = (zz_seq_head_t *)args->arg0;
    if (m != 0) args->local.data0 = m->count;
}

static void zz_after(hook_fargs2_t *args, void *udata)
{
    zz_seq_head_t *m = (zz_seq_head_t *)args->arg0;
    unsigned long start, end;
    if (m == 0 || !is_target_reader()) return;      /* ctl0 <pid> 指定读者 */
    start = (unsigned long)args->local.data0;
    end = m->count;
    if (m->size != 0 && end > m->size) end = m->size;
    zz_cloak_range(m->buf, start, end);             /* 等长改写 [start,end) */
}

/* 5）__NR_mprotect before 回调：保住 Vector 刚装好的 hook 页 */
#define ZZ_RWX_SLOTS 8
static unsigned long zz_rwx_pages[ZZ_RWX_SLOTS];
static int zz_mprotect_hooked = 0;

static void zz_mprotect_before(hook_fargs4_t *args, void *udata)
{
    unsigned long addr = (unsigned long)syscall_argn(args, 0);
    unsigned long len  = (unsigned long)syscall_argn(args, 1);
    unsigned long prot = (unsigned long)syscall_argn(args, 2);
    unsigned long pg   = addr & ~0xFFFUL;
    int i, slot = -1;
    if (target_tgid <= 0) return;

    /* ① prot=7, len∈[0x400,0x500]：记下框架装 inline hook 的 RWX 页 */
    if (prot == 7 && len >= 0x400UL && len <= 0x500UL) {
        for (i = 0; i < ZZ_RWX_SLOTS; i++) {
            if (zz_rwx_pages[i] == pg) return;
            if (zz_rwx_pages[i] == 0 && slot < 0) slot = i;
        }
        if (slot >= 0) zz_rwx_pages[slot] = pg;
        return;
    }
    /* ② 同页 prot=5, len=0x1000：跳过这次收权，让 hook 页保持 RWX */
    if (prot == 5 && len == 0x1000UL) {
        for (i = 0; i < ZZ_RWX_SLOTS; i++) {
            if (zz_rwx_pages[i] != pg) continue;
            args->skip_origin = 1;
            args->ret = 0;
            return;
        }
    }
}

static long zz_init(const char *args, const char *event, void *__user reserved)
{
    /* 4）安装点 + 控制口 */
    kf_task_pid_nr_ns = (int (*)(void *, int, void *))
        kallsyms_lookup_name("__task_pid_nr_ns");
    kf_show_map_vma = (void *)kallsyms_lookup_name("show_map_vma");
    kf_show_smap    = (void *)kallsyms_lookup_name("show_smap");
    if (kf_show_map_vma == 0) return -1;
    hook_wrap2(kf_show_map_vma, zz_before, zz_after, 0);
    if (kf_show_smap != 0)
        hook_wrap2(kf_show_smap, zz_before, zz_after, 0);
    {
        hook_err_t kerr = hook_syscalln(__NR_mprotect, 4, zz_mprotect_before, 0, 0);
        if (kerr) pr_info("[zzmapscloak] hook_syscalln mprotect failed err=%d\n", (int)kerr);
        else zz_mprotect_hooked = 1;
    }
    pr_info("[zzmapscloak] init version=1.0.16 target=%d\n", target_tgid);
    return 0;
}

static long zz_control(const char *ctl_args, char *__user out_msg, int outlen)
{
    target_tgid = zz_parse_int(ctl_args);
    pr_info("[zzmapscloak] control target_tgid=%d\n", target_tgid);
    return 0;
}

static long zz_exit(void *__user reserved)
{
    if (kf_show_map_vma != 0) hook_unwrap(kf_show_map_vma, zz_before, zz_after);
    if (kf_show_smap != 0) hook_unwrap(kf_show_smap, zz_before, zz_after);
    if (zz_mprotect_hooked) {
        unhook_syscalln(__NR_mprotect, zz_mprotect_before, 0);
        zz_mprotect_hooked = 0;
    }
    return 0;
}

KPM_INIT(zz_init);
KPM_CTL0(zz_control);
KPM_EXIT(zz_exit);
