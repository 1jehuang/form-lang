"""Certificate generator for scripts/check-tso-debt.py.

The Python replay below is a hint only: it proposes the post state of each of
the 13 events. ./form proves every proposed state equal (dseq) to the trie
twin's evaluated event, the twin is proved against the real TsoDebt
chargeOn/round (FormLang/TsoDebtOracle.form, cert_trace), and the printed
rows are decided equal to the certified trace. A wrong hint fails to check.
"""
CPUS = [0, 1, 1, 2, 0, 256, 1, 2, 3, 0, 255, 1, 2]
KEYS = [(c, s, p) for c in range(1, 5) for s in range(c + 1) for p in (1, 7, 19)]


def replay(cap, start, p):
    m = [0] * 260; m[1] = start; clock = reads = waits = 0; rows = []; states = []
    for i, cpu in enumerate(CPUS):
        j = 4 + min(cpu, 255)
        if i == 10: clock += 57
        if i < 8:
            if m[1] == 0: m[2] += 1; m[3] += 1; m[j] += 1
            else: m[2] += 1; m[1] -= 1
        else:
            for _ in range(500):
                if m[j] == 0: break
                reads += 1
                d = m[:]
                k = (clock - d[0]) // p if clock >= d[0] else 0
                if k: d[0] += k * p; d[1] = min(cap, d[1] + k)
                if d[1]: d[1] -= 1; d[j] = m[j] - 1
                if d[j] == m[j]: waits += 1; clock += 3
                m = d
        rows.append([m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[259], sum(m[4:260]), clock, reads, waits])
        states.append((m[:], clock, reads, waits))
    return rows, states


def nb(v):
    return 'nz' if v == 0 else 'tbOne' if v == 1 else f'(n{v & 1} {nb(v >> 1)})'


def un(i):
    return 'zero' if i == 0 else f'(succ {un(i - 1)})'


def bl(xs):
    s = 'blnil'
    for x in reversed(xs): s = f'(blcons {nb(x)} {s})'
    return s


def trie(m, keys, d):
    if all(m[k] == 0 for k, _ in keys): return 'dz'
    if d == 0: return f'(dv {nb(m[keys[0][0]])})'
    lo = [(k, r >> 1) for k, r in keys if r & 1 == 0]; hi = [(k, r >> 1) for k, r in keys if r & 1]
    return f'(dnd {trie(m, lo, d - 1) if lo else "dz"} {trie(m, hi, d - 1) if hi else "dz"})'


def module(keys):
    out = ['import TsoDebtOracle', 'def f500 : Nat := mul n10 (mul n10 n5)']
    for cap, start, p in keys:
        tag = f'{cap}_{start}_{p}'; rows, states = replay(cap, start, p)
        prev = f'(dinit {nb(start)})'
        for i, (m, c, r, w) in enumerate(states):
            out.append(f'def s{tag}_{i} : DSt := (mkD {trie(m, [(k, k) for k in range(260)], 9)} {nb(c)} {nb(r)} {nb(w)} {nb(sum(m[4:260]))})')
            out.append(f'theorem e{tag}_{i} : Holds (dseq (devt f500 {nb(cap)} {nb(p)} {un(i)} {nb(CPUS[i])} {prev}) s{tag}_{i}) := decide')
            prev = f's{tag}_{i}'
        def rws(i): return 'blnil' if i == 13 else f'(drow s{tag}_{i} {rws(i + 1)})'
        def chain(i):
            if i == 13: return f'(cert_nil f500 {nb(cap)} {nb(p)} {un(13)} s{tag}_12)'
            b0 = f'(dinit {nb(start)})' if i == 0 else f's{tag}_{i - 1}'
            return f'(cert_cons f500 {nb(cap)} {nb(p)} {nb(CPUS[i])} {bl(CPUS[i + 1:])} {rws(i + 1)} {un(i)} {b0} s{tag}_{i} e{tag}_{i} {chain(i + 1)})'
        flat = [x for r in rows for x in r]
        out.append(f'theorem c{tag} : Eq NList (trace f500 (val {nb(cap)}) (val {nb(start)}) (val {nb(p)})) (blval {rws(0)}) := '
                   f'cert_trace f500 {nb(cap)} {nb(start)} {nb(p)} {rws(0)} {chain(0)}')
        out.append(f'theorem r{tag} : Holds (dbleq {rws(0)} {bl(flat)}) := decide')
        # rows are the certified trace, as plain numbers
        out.append(f'theorem t{tag} : Eq NList (trace f500 (val {nb(cap)}) (val {nb(start)}) (val {nb(p)})) (blval {bl(flat)}) := '
                   f'@eq_trans NList (trace f500 (val {nb(cap)}) (val {nb(start)}) (val {nb(p)})) (blval {rws(0)}) (blval {bl(flat)}) c{tag} (dbleq_sound {rws(0)} {bl(flat)} r{tag})')
    return '\n'.join(out) + '\n'
