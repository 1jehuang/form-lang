// A single workgroup checks that all records were relayed verbatim. Guest
// stdout doubles as the compiler request arena. Only the immutable input
// module is compared, never a request copied back through the CPU.
#define RECORD 1036u
#define LANE get_local_id(0)
#define LANES get_local_size(0)
kernel void admit(global VM *vm, global const uchar *ram, uint start, uint jobs,
                  global uint *requests) {
    local uint bad;
    uint n = jobs * RECORD;
    if (!LANE) {
        uint2 gap = handoff(n, vm->written);
        bad = !vm->done || vm->error || vm->status || !vm->exit_seen || vm->stage ||
              vm->boots != 1 || !vm->traps || !vm->syscalls || !vm->schedule || !vm->dispatches ||
              gap.x || gap.y || start > MEM_BYTES || n > MEM_BYTES - start;
    }
    barrier(CLK_LOCAL_MEM_FENCE);
    uint diff = 0;
    if (start <= MEM_BYTES && n <= MEM_BYTES - start) {
        for (uint i = LANE; i < n; i += LANES)
            diff |= ((global uchar *)requests)[i] ^ ram[start + i];
    }
    if (diff) atomic_or(&bad, 1u);
    barrier(CLK_LOCAL_MEM_FENCE | CLK_GLOBAL_MEM_FENCE);
    if (bad) {
        // Poison *every* length, even if a valid-looking prefix arrived.
        for (uint j = LANE; j < jobs; j += LANES)
            requests[j * (RECORD / 4)] = 0;
    } else if (!LANE)
        vm->flags = 1;
}

// Commit only after every tile succeeds. A late failure erases even the
// first ELF header. The separate CPU oracle is still mandatory at export.
kernel void retire(global VM *vm, global uint *reply, uint groups, uint width, uint tiles,
                   uint tile, uint quantum, uint words) {
    local uint bad;
    if (!LANE) bad = vm->flags != 1;
    barrier(CLK_LOCAL_MEM_FENCE);
    uint diff = 0;
    for (uint i = LANE; i < groups; i += LANES) {
        uint4 t = vload4(i, reply);
        uint size = min(tile, width - (i % tiles) * tile);
        diff |= t.x | (t.y ^ size) | t.z | (t.w ^ ((size + quantum - 1) / quantum));
    }
    if (diff) atomic_or(&bad, 1u);
    barrier(CLK_LOCAL_MEM_FENCE | CLK_GLOBAL_MEM_FENCE);
    if (bad) {
        for (uint i = 4 * groups + LANE; i < words; i += LANES)
            reply[i] = 0;
    } else if (!LANE)
        vm->flags = 2;
}
