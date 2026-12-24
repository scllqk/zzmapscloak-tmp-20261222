# zzmapscloak

KPM for Android VMP-protected apps: equal-length rewrite of 4 maps needles
(`frida-agent-64.so`, `re.frida.server`, `/data/local/`, `/data/adb/`) on
`show_map_vma` / `show_smap` read path, target-tgid scoped via `ctl0`.

Build via GitHub Actions (mkpms harness). Do not build locally.
