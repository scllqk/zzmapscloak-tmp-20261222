#pragma GCC optimize("no-tree-loop-distribute-patterns")
/*
 * zz_maps_cloak.c — /proc/<pid>/maps 读侧等长改写模块
 *
 * 做法：在内核 show_map_vma / show_smap 输出路径上挂钩，对目标进程读到的文本
 *       做「等长空格替换」，行长、行数、m->count 全不变；不删行、不改权限位。
 *       命中行归一为匿名映射尾部，并缩短超大匿名 r-xp 行的结束地址。
 *
 * ctl0: 0 = 所有读者；<pid> = 仅该 tgid 的读；-1 = 关闭（默认 -1，安全）
 */

#include <compiler.h>
#include <hook.h>
#include <kpmodule.h>
#include <kputils.h>
#include <ksyms.h>
#include <ktypes.h>
#include <asm/current.h>
#include <linux/printk.h>
#include <linux/ptrace.h>
#include <linux/string.h>
#include <syscall.h>

#ifndef PROT_READ
#define PROT_READ  0x1
#define PROT_WRITE 0x2
#define PROT_EXEC  0x4
#endif

KPM_NAME("zzmapscloak");
KPM_VERSION("1.0.8");
KPM_LICENSE("GPL v2");
KPM_AUTHOR("scllqk");
KPM_DESCRIPTION("equal-length maps needle rewrite");

/* 只读 seq_file 的前 4 个字段（struct mutex 之前），绝不碰 ->private */
typedef struct zz_seq_head {
    char *buf;
    unsigned long size;
    unsigned long from;
    unsigned long count;
} zz_seq_head_t;

/* 4 个 needle */
static const char *const needles[4] = {
    "frida-agent-64.so",
    "re.frida.server",
    "/data/local/",
    "/data/adb/",
};
static const unsigned int needle_lens[4] = { 17, 15, 12, 10 };

static int target_tgid = -1;      /* 默认关闭，必须 ctl0 显式打开 */
static unsigned long cloak_hits = 0;

static int (*kf_task_pid_nr_ns)(void *, int, void *);
static void *kf_show_map_vma;
static void *kf_show_smap;

/* ---- 不依赖 libc 的最小字符串工具（在长度 hlen 的缓冲区里找子串，
        seq_file 缓冲区不以 NUL 结尾，也不让 GCC 优化成 strlen/memcpy）---- */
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

static int zz_hexv(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

/*
 * 对「匿名 r-xp 行（尾部 " r-xp 00000000 00:00 0"+全空格）且 size>2MB」，
 * 把结束地址改成 start+0x100000（size=1MB ≤ 0x200000），使按段大小筛选的
 * 内存扫描跳过该映射。
 */
static int zz_fix_big_anon_rx(char *line, unsigned long len)
{
    static const char tail[] = " r-xp 00000000 00:00 0";
    unsigned long i = 0, start = 0, end = 0, k;
    int w, h;

    w = 0;
    while (i < len && (h = zz_hexv(line[i])) >= 0 && w < 16) {
        start = (start << 4) | (unsigned long)h;
        i++; w++;
    }
    if (w == 0 || i >= len || line[i] != '-') return 0;
    i++; w = 0;
    while (i < len && (h = zz_hexv(line[i])) >= 0 && w < 16) {
        end = (end << 4) | (unsigned long)h;
        i++; w++;
    }
    if (w == 0) return 0;
    if (i + sizeof(tail) - 1 > len) return 0;
    for (k = 0; k < sizeof(tail) - 1; k++)
        if (line[i + k] != tail[k]) return 0;
    k = i + sizeof(tail) - 1;
    while (k < len && line[k] == ' ') k++;
    if (k != len) return 0;
    if (end <= start || end - start <= 0x200000UL) return 0;
    {
        unsigned long ne = start + 0x100000UL;
        char tmp[16];
        for (k = 0; k < (unsigned long)w; k++) {
            int d = (int)(ne & 0xF);
            tmp[w - 1 - k] = (char)(d < 10 ? ('0' + d) : ('a' + d - 10));
            ne >>= 4;
        }
        if (ne != 0) return 0;          /* 新值超原宽度，放弃 */
        for (k = 0; k < (unsigned long)w; k++)
            line[i - (unsigned long)w + k] = tmp[k];
        cloak_hits++;
        return 1;
    }
}

/* 只按「读进程」过滤：root shell cat /proc/<pid>/maps 仍是原始对照 */
static int is_target_reader(void)
{
    if (target_tgid < 0) return 0;
    if (target_tgid == 0) return 1;
    if (kf_task_pid_nr_ns == 0) return 0;
    /* __task_pid_nr_ns(current, PIDTYPE_TGID=1, NULL) */
    return kf_task_pid_nr_ns((void *)current, 1, 0) == target_tgid;
}

/* 单行等长改写：把命中的 needle 逐字节替换成空格，行长完全不变；命中行随后
   整段归一为匿名映射行（offset/dev/inode 全改 00000000 00:00 0，路径填充空格），
   避免残留 /memfd:、"(deleted)"、畸形 offset 等新的可检测特征。*/
static void zz_blank(char *p, unsigned int n)
{
    unsigned int k;
    for (k = 0; k < n; k++) p[k] = ' ';
}

static int zz_cloak_line(char *line, unsigned long len)
{
    int changed = 0;
    int needle_hit = 0;
    int i;

    for (i = 0; i < 4; i++) {
        unsigned int nl = needle_lens[i];
        unsigned long pos = 0;
        if (len < nl) continue;
        while (pos + nl <= len) {
            const char *hit = zz_find(line + pos, len - pos, needles[i], nl);
            unsigned long off;
            if (hit == 0) break;
            off = (unsigned long)(hit - line);
            zz_blank(line + off, nl);
            cloak_hits++;
            changed++;
            needle_hit = 1;
            pos = off + nl;
        }
    }
    if (needle_hit) {
        /*
         * 行结构: "<addr>-<addr> <perms> <offset> <dev> <inode> <path>"
         * 第 2 个空格在 perms 之后；offset 从该空格后一字节开始，其后整段清零，
         * 重写为匿名映射尾部："00000000 00:00 0"。
         */
        unsigned long p = 0, sp = 0;
        for (; p < len; p++) {
            if (line[p] == ' ' && ++sp == 2) break;
        }
        if (sp == 2 && p + 1 < len) {
            p++;                          /* offset 字段起点 */
            zz_blank(line + p, len - p);
            line[p + 0]  = '0'; line[p + 1]  = '0'; line[p + 2]  = '0'; line[p + 3]  = '0';
            line[p + 4]  = '0'; line[p + 5]  = '0'; line[p + 6]  = '0'; line[p + 7]  = '0';
            line[p + 8]  = ' ';
            line[p + 9]  = '0'; line[p + 10] = '0'; line[p + 11] = ':';
            line[p + 12] = '0'; line[p + 13] = '0';
            line[p + 14] = ' ';
            line[p + 15] = '0';
            cloak_hits++;
        }
    }
    /* 必须在 needle 归一之后再调（原始行 tail 含 offset/dev/inode/path） */
    changed += zz_fix_big_anon_rx(line, len);
    return changed;
}

/* 处理 show_map_vma / show_smap 追加到 seq_file 的那一段 [start, end) */
static void zz_cloak_range(char *buf, unsigned long start, unsigned long end)
{
    unsigned long pos = start;
    if (buf == 0 || end <= start || end > 65536) return;
    while (pos < end) {
        unsigned long lstart = pos;
        while (pos < end && buf[pos] != '\n') pos++;
        zz_cloak_line(buf + lstart, pos - lstart);
        if (pos < end) pos++;   /* 跳过 '\n' */
    }
}

static void zz_before(hook_fargs2_t *args, void *udata)
{
    zz_seq_head_t *m = (zz_seq_head_t *)args->arg0;
    if (m != 0) args->local.data0 = m->count;
}

static void zz_after(hook_fargs2_t *args, void *udata)
{
    zz_seq_head_t *m = (zz_seq_head_t *)args->arg0;
    unsigned long start, end;
    if (m == 0 || !is_target_reader()) return;
    start = (unsigned long)args->local.data0;
    end = m->count;
    if (m->size != 0 && end > m->size) end = m->size;
    zz_cloak_range(m->buf, start, end);
}

static int zz_kill_hooked = 0;
static unsigned long zz_kill_skips = 0;
static int zz_mprotect_hooked = 0;
static unsigned long zz_mprotect_fixes = 0;
static long (*kf_sys_mprotect)(const struct pt_regs *) = 0;

/*
 * 外部框架将部分代码映射拆成只读段后，目标进程尝试 mprotect(PROT_RWX)
 * 会被 execmod 拒绝（EACCES），随后直接写该页触发 SIGSEGV。
 * 这里只在该 syscall 真正返回 -EACCES、且请求含 PROT_EXEC 时，
 * 对同一区间以 PROT_READ|PROT_WRITE 重试并把返回值改为 0。
 */
static void zz_mprotect_before(hook_fargs4_t *args, void *udata)
{
    args->local.data0 = (uint64_t)syscall_argn(args, 0);
    args->local.data1 = (uint64_t)syscall_argn(args, 1);
    args->local.data2 = (uint64_t)syscall_argn(args, 2);
}

static void zz_mprotect_after(hook_fargs4_t *args, void *udata)
{
    unsigned long addr, len, prot;
    struct pt_regs regs;
    long rc;

    if (target_tgid <= 0 || kf_task_pid_nr_ns == 0 ||
        (int)kf_task_pid_nr_ns((void *)current, 1, 0) != target_tgid) return;
    if ((long)(args->ret) != -13) return;             /* -EACCES */
    addr = (unsigned long)(args->local.data0);
    len  = (unsigned long)(args->local.data1);
    prot = (unsigned long)(args->local.data2);
    if (!(prot & PROT_EXEC) || len == 0 || kf_sys_mprotect == 0) return;

    memset(&regs, 0, sizeof(regs));
    regs.regs[0] = addr;
    regs.regs[1] = len;
    regs.regs[2] = PROT_READ | PROT_WRITE;
    rc = kf_sys_mprotect(&regs);
    if (rc != 0) return;
    args->ret = 0;
    zz_mprotect_fixes++;
    if (zz_mprotect_fixes <= 10)
        pr_info("[zzmapscloak] mprotect rw addr=%lx len=%lx fix=%lu\n",
                addr, len, zz_mprotect_fixes);
}

/*
 * 对目标进程自身的 kill(9) 拦截并返回 -1（跳过原始 syscall），
 * 避免自杀信号成功返回后继续走到后续终止逻辑。
 */
static void zz_kill_before(hook_fargs4_t *args, void *udata)
{
    int pid, sig;
    if (target_tgid <= 0) return;
    pid = (int)syscall_argn(args, 0);
    sig = (int)syscall_argn(args, 1);
    if (sig != 9 || pid != target_tgid) return;
    if (kf_task_pid_nr_ns != 0 &&
        (int)kf_task_pid_nr_ns((void *)current, 1, 0) != target_tgid) return;
    args->skip_origin = 1;
    args->ret = (unsigned long)-1;   /* -1 -> 走 syscall 错误分支(idx 168)，而不是 success(idx 251)→brk #1 */
    zz_kill_skips++;
    if (zz_kill_skips <= 10)
        pr_info("[zzmapscloak] kill9 skipped pid=%d ret=-1\n", pid);
}

static long zz_init(const char *args, const char *event, void *__user reserved)
{
    kf_task_pid_nr_ns = (int (*)(void *, int, void *))
        kallsyms_lookup_name("__task_pid_nr_ns");
    kf_show_map_vma = (void *)kallsyms_lookup_name("show_map_vma");
    kf_show_smap = (void *)kallsyms_lookup_name("show_smap");
    kf_sys_mprotect = (long (*)(const struct pt_regs *))
        kallsyms_lookup_name("__arm64_sys_mprotect");

    if (kf_show_map_vma == 0) {
        pr_info("[zzmapscloak] show_map_vma not found, abort\n");
        return -1;
    }
    hook_wrap2(kf_show_map_vma, zz_before, zz_after, 0);
    if (kf_show_smap != 0)
        hook_wrap2(kf_show_smap, zz_before, zz_after, 0);

    if (kf_sys_mprotect != 0) {
        hook_err_t kerr = hook_syscalln(__NR_mprotect, 3,
                                        zz_mprotect_before, zz_mprotect_after, 0);
        if (kerr) pr_info("[zzmapscloak] hook_syscalln mprotect failed err=%d\n", (int)kerr);
        else zz_mprotect_hooked = 1;
    }

    {
        hook_err_t kerr = hook_syscalln(__NR_kill, 2, zz_kill_before, 0, 0);
        if (kerr) pr_info("[zzmapscloak] hook_syscalln kill failed err=%d\n", (int)kerr);
        else zz_kill_hooked = 1;
    }

    pr_info("[zzmapscloak] init version=1.0.8 target=%d "
            "hooks=show_map_vma%s\n",
            target_tgid, kf_show_smap != 0 ? ",show_smap" : "");
    return 0;
}

static long zz_control(const char *ctl_args, char *__user out_msg, int outlen)
{
    target_tgid = zz_parse_int(ctl_args);
    pr_info("[zzmapscloak] control target_tgid=%d hits=%lu\n",
            target_tgid, cloak_hits);
    return 0;
}

static long zz_exit(void *__user reserved)
{
    if (kf_show_map_vma != 0) hook_unwrap(kf_show_map_vma, zz_before, zz_after);
    if (kf_show_smap != 0) hook_unwrap(kf_show_smap, zz_before, zz_after);
    if (zz_kill_hooked) { unhook_syscalln(__NR_kill, zz_kill_before, 0); zz_kill_hooked = 0; }
    if (zz_mprotect_hooked) { unhook_syscalln(__NR_mprotect, zz_mprotect_before, zz_mprotect_after); zz_mprotect_hooked = 0; }
    pr_info("[zzmapscloak] exit hits=%lu kill_skips=%lu mprotect_fixes=%lu\n",
            cloak_hits, zz_kill_skips, zz_mprotect_fixes);
    return 0;
}

KPM_INIT(zz_init);
KPM_CTL0(zz_control);
KPM_EXIT(zz_exit);
