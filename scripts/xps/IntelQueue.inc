static int testIntelQueue(void) {
    extern uint64_t xqeBuild(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_xqeBuild");
    /* Linux v6.14 xe_drm.h, independent native-layout oracle. */
    struct xqeExec {
        uint64_t extensions;
        uint32_t exec_queue_id, num_syncs;
        uint64_t syncs, address;
        uint16_t num_batch_buffer, pad[3];
        uint64_t reserved[2];
    };
    struct xqeSync {
        uint64_t extensions;
        uint32_t type, flags;
        union { uint32_t handle; uint64_t addr; };
        uint64_t timeline_value, reserved[2];
    };
    struct xqePacket { struct xqeExec exec; struct xqeSync deps[2]; } expected;
    if (sizeof(struct xqeExec)!=56 || sizeof(struct xqeSync)!=48 || sizeof expected!=152 ||
        offsetof(struct xqePacket,deps)!=56 || offsetof(struct xqeExec,extensions)!=0 ||
        offsetof(struct xqeExec,exec_queue_id)!=8 || offsetof(struct xqeExec,num_syncs)!=12 ||
        offsetof(struct xqeExec,syncs)!=16 || offsetof(struct xqeExec,address)!=24 ||
        offsetof(struct xqeExec,num_batch_buffer)!=32 || offsetof(struct xqeExec,pad)!=34 ||
        offsetof(struct xqeExec,reserved)!=40 || offsetof(struct xqeSync,extensions)!=0 ||
        offsetof(struct xqeSync,type)!=8 || offsetof(struct xqeSync,flags)!=12 ||
        offsetof(struct xqeSync,handle)!=16 || offsetof(struct xqeSync,addr)!=16 ||
        offsetof(struct xqeSync,timeline_value)!=24 || offsetof(struct xqeSync,reserved)!=32) return __LINE__;
    static uint64_t arena[2048] __attribute__((aligned(4096)));
    static uint64_t snapshot[2048];
    uint64_t *cert=arena+520, *out=cert+7;
    uint64_t p=(uint64_t)(uintptr_t)out, c=(uint64_t)(uintptr_t)cert;
    const uint64_t top=1ULL<<47, wide=1ULL<<32;
    const uint64_t good[7]={(uint64_t)(uintptr_t)arena,top-4096,4096,72,wide-1,0x80000001,0xfeedbeef};
    memset(arena,0xa5,sizeof arena);
    memcpy(cert,good,sizeof good);
    memset(&expected,0,sizeof expected);
    expected.exec.exec_queue_id=0xffffffffu;
    expected.exec.num_syncs=2;
    expected.exec.syncs=p+sizeof(struct xqeExec);
    expected.exec.address=top-4096;
    expected.exec.num_batch_buffer=1;
    expected.deps[0].handle=0x80000001;
    expected.deps[1].flags=1;
    expected.deps[1].handle=0xfeedbeef;
    memcpy(snapshot,arena,sizeof arena);
    memcpy(snapshot+527,&expected,sizeof expected);
    if (xqeBuild(p,152,c,56)!=152 || memcmp(snapshot,arena,sizeof arena)) return __LINE__;
    cert[3]=48;
    memset(out,0x5a,152);
    if (xqeBuild(p,152,c,56)!=152 || memcmp(out,&expected,sizeof expected)) return __LINE__;
    memset(out,0x5a,152);
    const uint64_t bad[][2]={{0,0},{0,good[0]+8},{0,c&~4095ULL},{0,top},{1,0},{1,4097},
        {1,top},{1,~4095ULL},{2,4095},{2,~0ULL},{3,0},{3,47},{3,49},{3,71},{3,73},{4,0},{4,wide},
        {5,0},{5,wide},{6,0},{6,wide},{6,good[5]}};
    for (size_t i=0;i<sizeof bad/sizeof bad[0];++i) {
        memcpy(cert,good,sizeof good);
        cert[bad[i][0]]=bad[i][1];
        memcpy(snapshot,arena,sizeof arena);
        if (xqeBuild(p,152,c,56) || memcmp(snapshot,arena,sizeof arena)) return __LINE__;
    }
    memcpy(cert,good,sizeof good);
    memcpy(snapshot,arena,sizeof arena);
    const uint64_t args[][4]={{p,151,c,56},{p,~0ULL,c,56},{p,152,c,55},{p,152,c,~0ULL},
        {0,152,c,56},{p,152,0,56},{p+1,152,c,56},{p,152,c+1,56},{top-144,152,c,56},
        {p,152,top-48,56},{~7ULL,152,c,56},{p,152,~7ULL,56},{c,152,c,56},
        {c-144,152,c,56},{p-8,152,c,56},{good[0]+4088,152,c,56}};
    for (size_t i=0;i<sizeof args/sizeof args[0];++i) {
        const uint64_t *a=args[i];
        if (xqeBuild(a[0],a[1],a[2],a[3]) || memcmp(snapshot,arena,sizeof arena)) return __LINE__;
    }
    return 0;
}
