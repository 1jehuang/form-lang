extern uint64_t nxEdit(uint64_t, uint64_t) __asm__("fk_2_nxEdit");

static int nteReject(uint64_t *box, uint64_t key) {
    uint64_t saved[66];
    memcpy(saved, box, sizeof saved);
    return nxEdit((uint64_t)(uintptr_t)(box + 1), key) == 0 &&
           memcmp(saved, box, sizeof saved) == 0;
}

static int testPanelNote(void) {
    uint64_t box[66] = {0}, *p = box + 1;
    uint64_t addr = (uint64_t)(uintptr_t)p;
    unsigned char *s = (unsigned char *)(p + 2);
    box[0] = p[62] = p[63] = box[65] = UINT64_MAX;
    if (!nteReject(box, 8) || !nteReject(box, 258) || !nteReject(box, 259)) return __LINE__;
    if (!nteReject(box, 31) || !nteReject(box, 91) || !nteReject(box, UINT64_MAX)) return __LINE__;
    if (nxEdit(addr, 'A') != 1 || nxEdit(addr, 'C') != 1 || nxEdit(addr, 258) != 1) return __LINE__;
    if (nxEdit(addr, 'B') != 1 || p[0] != 3 || p[1] != 2 || memcmp(s, "ABC", 3)) return __LINE__;
    if (nxEdit(addr, 8) != 1 || p[0] != 2 || p[1] != 1 || memcmp(s, "AC", 2)) return __LINE__;
    if (nxEdit(addr, 13) != 1 || p[0] != 49 || p[1] != 48 || s[0] != 'A' || s[48] != 'C') return __LINE__;
    for (size_t i = 1; i < 48; ++i) if (s[i] != 32) return __LINE__;
    if (nxEdit(addr, 256) != 1 || p[1] || !nteReject(box, 256)) return __LINE__;
    if (nxEdit(addr, 257) != 1 || p[1] != 48 || !nteReject(box, 257)) return __LINE__;
    if (nxEdit(addr, 259) != 1 || p[1] != 49 || !nteReject(box, 259)) return __LINE__;
    memset(s, 'Z', 432);
    p[0] = 432;
    p[1] = 0;
    if (nxEdit(addr, 13) != 1 || p[0] != 480 || p[1] != 48) return __LINE__;
    for (size_t i = 0; i < 480; ++i) if (s[i] != (i < 48 ? ' ' : 'Z')) return __LINE__;
    if (!nteReject(box, 13) || !nteReject(box, 'Z')) return __LINE__;
    if (nxEdit(addr, 8) != 1 || p[0] != 479 || p[1] != 47 || s[47] != 'Z') return __LINE__;
    p[1] = 0;
    if (!nteReject(box, 13) || nxEdit(addr, 'A') != 1 || s[479] != 'Z') return __LINE__;
    s[479] = 0;
    if (!nteReject(box, 8)) return __LINE__;
    s[479] = 'Z';
    p[1] = 481;
    if (!nteReject(box, 258)) return __LINE__;
    p[1] = 1;
    p[0] = 481;
    if (!nteReject(box, 8)) return __LINE__;
    p[0] = UINT64_MAX;
    if (!nteReject(box, 259)) return __LINE__;
    if (box[0] != UINT64_MAX || p[62] != UINT64_MAX || p[63] != UINT64_MAX || box[65] != UINT64_MAX) return __LINE__;
    return 0;
}
