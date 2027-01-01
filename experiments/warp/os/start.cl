// Native entry for the fixed 128 MiB RAM profile. Establish the page map
// required by kRights on-device. The supervisor checks it at both cuts.
static void start_pages(Device *d) {
    const uint root = BOOT_ROOT, low = root + 4096, dir = low + 4096;
    const uint high = dir + 4096, map = high + 4096, leaves = map + 3*4096;
    const ulong nx = 1UL << 63;
    RAM = d->ram;
    write_phys(ram, root, 8, low | 7);
    write_phys(ram, low, 8, dir | 7);
    write_phys(ram, root + 2048, 8, high | 3);
    for (uint i = 0; i < 3; ++i) write_phys(ram, high + 8*i, 8, (map + 4096*i) | 3);
    for (uint i = 0; i < 2; ++i) {
        ulong table = (leaves + 4096*i) | 3;
        write_phys(ram, dir + 8*i, 8, table);
        write_phys(ram, map + 8*i, 8, table | nx);
    }
    for (uint i = 0; i < 1024; ++i) {
        uint p = i * 4096;
        ulong flags = p >= 0x100000 && p < RO_START ? 1UL : nx | (p >= RW_START ? 3UL : 1UL);
        write_phys(ram, leaves + 8*i, 8, p | flags);
    }
    for (uint i = 2; i < 1536; ++i)
        write_phys(ram, map + 8*i, 8, ((ulong)i << 21) | nx | 0x83);
    d->vm.r[CR3] = root;
    d->vm.r[CR0] = 0x80000000;
    d->vm.fp[0] = 0x37f;
    d->vm.fp[3] = 0x1f80;
}

static NOINLINE ulong start_form(Device *d) {
    start_pages(d);
    F_kernelStart(d, MBI);
    if (d->vm.error || d->vm.done) return 0;
    if (!d->entered) return fault(d, BAD_HALT);
    d->entered = 0;
    d->vm.user = 1;
    check_text(&d->vm, d->ram, d->app);
    CHECK();
    ulong argc = uload(d, d->sp, 8);
    CHECK();
    ulong result = F_fpMain(d, argc, d->sp + 8);
    CHECK();
    trap(d, 256, 60, result, 0, 0);
    CHECK();
    return fault(d, BAD_HALT);
}

// One launch contains all of boot, scheduling, fault service, I/O and exit.
// There is no opcode buffer, site map, indirect jump or per-turn host launch.
kernel void boot(global uchar *records, RAM, VMIO, global const uchar *app,
                 uint limit, uint slots) {
    size_t i = get_global_id(0);
    if (slots > 4 || i >= slots || cap > 1024*1036) return;
    Device d = {0};
    d.ram = ram + i * MEM_BYTES;
    d.noise = noise + i * 130;
    d.logbuf = logbuf + i * TRACE_CAP;
    d.out = out + i * (cap + 64);
    d.cap = cap;
    d.app = app;
    d.limit = min(limit, 2097152u);
    d.bulk = MEM_BYTES;
    d.vm.slices = 1;
    start_form(&d);
    *((global VM *)(records + i * 1024)) = d.vm;
}
