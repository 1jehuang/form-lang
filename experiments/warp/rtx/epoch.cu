// All kernels use 64 lanes. The launcher supplies fixed, bounded dimensions.
// Only grid coordinates select addresses. No tenant chooses a pointer or a block.
#define FN static __device__ __forceinline__
#define LANE threadIdx.x
#define LANES 64u
#define GUARD 16u
#define POISON 0xa5a5a5a5u

// A warp reduction alone cannot implement a Form workgroup collective.
FN uint team_max(uint *pair, uint value) {
    uint part = __reduce_max_sync(0xffffffffu, value);
    if ((LANE & 31u) == 0) pair[LANE >> 5] = part;
    __syncthreads();
    uint result = max(pair[0], pair[1]);
    __syncthreads();
    return result;
}

/* POLICIES */
/* WARP */

enum { FUSED, REPARSE, SHARE };
struct Mail { uint owner, seq, port; Request req; };
struct Plan { uint error, tape[256]; };
struct Team { uint swap[64], pair[2]; };
struct Scratch {
    union { wfr_lexed lex; uint tape[256+32+16+2*(MAX_OPS+1)]; } u;
    uint ir[2*MAX_OPS], error, count;
};
static_assert(sizeof(Mail)==1048 && sizeof(Plan)==1028 && sizeof(uint4)==16, "record ABI");

// First page: one successor per tenant, then one receipt per mailbox. Every
// mailbox has a private prefix, table and two guards, including rejected ones.
FN uint *payload(uint4 *out, uint tenants, uint slots, uint slot, uint width) {
    return (uint *)(out + tenants + slots) + slot * (512 + width + 2*GUARD) + GUARD;
}

// State = (owner, next sequence, remaining entry credits, permitted service).
// Reserve the whole tenant window once, even when a post is malformed. The
// immutable input page and the next page never alias. No inter-block lock.
FN uint admit(Team &team, uint4 state, const Mail &m, uint posts, uint width,
              uint post, uint tile, uint4 *next) {
    uint cost = width * posts;
    bool allowed = state.x != 0 && state.w == 1;
    bool funded = grant(cost, state.z) == cost;
    bool room = state.y <= 0xffffffffu - posts;
    if (LANE == 0 && post == 0 && tile == 0) {
        uint2 charge = debit(cost, state.z, cost);
        *next = allowed && funded && room ?
            make_uint4(state.x, state.y + posts, charge.y, state.w) : state;
    }
    uint word = 0;
    switch (LANE) {
        case 0: word = m.owner; break;
        case 1: word = state.x; break;
        case 2: word = m.seq; break;
        case 3: word = state.y + post; break;
        case 4: word = m.port; break;
        case 5: word = state.w; break;
        case 6: word = m.req.len > 1024 || m.req.fuel != width || m.req.quantum != 256; break;
        case 8: word = !allowed; break;
        case 10: word = !funded; break;
        case 12: word = !room; break;
    }
    return form_gate(word, team.swap, team.pair);
}

// A lane may see an arithmetic fault on the final word. All lanes vote
// before publishing, even when the final tile is shorter than the team.
FN uint run(Team &team, const uint *tape, uint *obj, uint first, uint count, uint error) {
    uint fault = 0;
    if (!error) {
        for (uint i = LANE; i < count; i += LANES)
            obj[512 + first + i] = evaluate(tape, first + i, &fault);
    }
    return form_vote(error ? error : fault * 4u, team.swap, team.pair);
}

FN void finish(Team &team, uint4 owner, uint4 *receipt, uint slot, uint *obj,
               uint width, uint error) {
    uint words = 512 + width;
    if (LANE < GUARD && ((obj - GUARD)[LANE] != POISON || obj[words + LANE] != POISON))
        error = 13;
    uint result = form_vote(error, team.swap, team.pair);
    if (result) for (uint i = LANE; i < words; i += LANES) obj[i] = 0;
    __syncthreads();
    if (LANE == 0) *receipt = make_uint4(owner.x, slot, result, result ? 0u : 4u * words);
}

// The same compiled producer runs all three policies. Stripe across tenants,
// then posts, then tiles. SHARE materializes the compact tape once per slot.
// FUSED retains it in one block and retires there. REPARSE replicates work.
kernel void produce(const uint4 *state, const Mail *mail, uint4 *out, Plan *plans,
                    uint *status, uint tenants, uint posts, uint width, uint chunk, uint mode) {
    __shared__ Team team;
    __shared__ Scratch scratch;
    uint slots = tenants * posts, slot = blockIdx.x % slots, tile = blockIdx.x / slots;
    uint who = slot % tenants, post = slot / tenants;
    const Mail &m = mail[slot];
    uint4 owner = state[who];
    uint *obj = payload(out, tenants, slots, slot, width);
    uint error = admit(team, owner, m, posts, width, post, tile, out + who);
    if (!error) {
        if (!tile) for (uint j = LANE; j < 512; j += LANES) obj[j] = 0;
        // No stale shared bytes can enter a materialized Plan, even in holes
        // between the instruction and literal pools of the evaluator.
        for (uint i = LANE; i < 256; i += LANES) scratch.u.tape[i] = 0;
        __syncthreads();
        wfr_lex(m.req.text, m.req.len, &scratch.u.lex);
        __syncthreads();
        if (!LANE) {
            uint name = 0;
            scratch.count = compile_fn(&scratch.u.lex, m.req.len, scratch.ir, &name);
            uint bytes = lower(scratch.ir, scratch.count, scratch.u.tape);
            scratch.error = !scratch.count ? 1u : !bytes ? 2u : bytes > 1280 ? 3u : 0u;
            if (!scratch.error && !tile) {
                x64_frame((uchar *)obj + 768, bytes);
                object(obj, m.req.text, name, bytes, width);
            }
        }
        __syncthreads();
        error = scratch.error;
        if (!error && !tile) emit_x64(scratch.ir, scratch.count, (uchar *)obj + 768);
    }
    if (mode == SHARE) {
        if (!LANE) plans[slot].error = error;
        for (uint i = LANE; i < 256; i += LANES)
            plans[slot].tape[i] = error ? 0 : scratch.u.tape[i];
        return;
    }
    uint begin = tile * chunk, size = min(chunk, width - begin);
    error = run(team, scratch.u.tape, obj, begin, size, error);
    if (mode == FUSED) finish(team, owner, out + tenants + slot, slot, obj, width, error);
    else if (!LANE) status[blockIdx.x] = (size << 8) | error;
}

// A stream dependency publishes every Plan. No block waits for another block
// to be scheduled, and the host never sees intermediate compiler results.
kernel void fanout(const Plan *plans, uint4 *out, uint *status, uint tenants,
                   uint posts, uint width, uint chunk) {
    __shared__ Team team;
    __shared__ uint tape[256];
    uint slots = tenants * posts, slot = blockIdx.x % slots;
    uint first = (blockIdx.x / slots) * chunk, size = min(chunk, width - first);
    uint *obj = payload(out, tenants, slots, slot, width);
    for (uint i = LANE; i < 256; i += LANES) tape[i] = plans[slot].tape[i];
    __syncthreads();
    uint error = run(team, tape, obj, first, size, plans[slot].error);
    if (!LANE) status[blockIdx.x] = (size << 8) | error;
}

kernel void retire(const uint4 *state, uint4 *out, const uint *status, uint tenants,
                   uint posts, uint width, uint chunk) {
    __shared__ Team team;
    uint slots = tenants * posts, slot = blockIdx.x, error = 0;
    for (uint i = LANE; i * chunk < width; i += LANES) {
        uint v = status[i * slots + slot];
        uint size = min(chunk, width - i * chunk);
        error = max(error, (v >> 8) == size && (v & 255u) <= 12u ? v & 255u : 14u);
    }
    finish(team, state[slot % tenants], out + tenants + slot, slot,
           payload(out, tenants, slots, slot, width), width, error);
}

// Lab-only, never in a measured graph. Compare the entire device image with
// the first run, whose complete image is digested for independent verification.
kernel void compare_all(const uint *a, const uint *b, uint *mismatch, uint n) {
    uint i = blockIdx.x * LANES + LANE;
    if (i < n && a[i] != b[i]) atomicMin(mismatch, i);
}
