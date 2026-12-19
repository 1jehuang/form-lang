"""Measurement prototype: eager vs lazy-delta conversion on real Form frames.

NOT a checker and not trusted. It replays the wire actions that
`./form --proof-frame MODULE.form OUT` produces for the whole import
closure, and it mirrors bootstrap/term.form's typing rules closely enough to
measure work:

  eager  globals are transparent. A global action pushes its stored normal
         value, so every term is kept in full beta/iota normal form, as in
         term.form. Conversion is pointer equality, then eta and proof
         irrelevance.
  lazy   a global action pushes a folded constant. Terms are beta/iota
         normal with folded constants. Iota fires only on a literal
         constructor-headed major. Conversion is pointer equality first, then
         same-head argument comparison, then unfolding the later global
         (larger index = larger definitional height), with whnf forcing
         recursor majors on demand.

Simplifications, all logged in the stats: universe levels are normalized
structurally and symbolic mismatches are accepted (counted as
`level_lenient`). %rec types are trusted rather than synthesized. Fuel is one
unit per interned node, substitution step or whnf/conversion step, like
term.form's budget in spirit but not in exact count.

Usage: proto.py FRAME [--mode eager|lazy] [--fuel N]
"""
import struct
import sys
import time

sys.setrecursionlimit(1_000_000)


class Exhausted(Exception):
    pass


class Reject(Exception):
    pass


# ---------------------------------------------------------------- levels
def lsucc(l):
    return l + 1 if isinstance(l, int) else ('succ', l)


def lmax(a, b):
    if isinstance(a, int) and isinstance(b, int):
        return max(a, b)
    if a == 0:
        return b
    if b == 0 or a == b:
        return a
    return ('max',) + tuple(sorted((a, b), key=repr))


def limax(a, b):
    if b == 0:
        return 0
    if isinstance(b, int) and b > 0:
        return lmax(a, b)
    if isinstance(b, tuple) and b[0] == 'succ':
        return lmax(a, b)
    if a == b or a == 0:
        return b
    return ('imax', a, b)


# ---------------------------------------------------------------- terms
# Hash-consed nodes: (tag, a, b, extra). tags: S sort, V var, P pi, L lam,
# A app, C const(global), I ind, K ctor, R rec. fv = largest free index.
class N:
    __slots__ = ('tag', 'a', 'b', 'x', 'fv', 'h', '__weakref__')

    def __repr__(self):
        return f'{self.tag}({self.a!r},{self.b!r})'


class Kernel:
    def __init__(self, mode, fuel):
        self.mode = mode
        self.fuel = fuel
        self.table = {}
        self.globals = []         # (value, type, kind) kind: def/thm/ind/ctor/rec
        self.ctor_info = {}       # global -> (family, index, arity, recursive positions)
        self.family_ctors = {}    # family global -> [ctor globals]
        self.rec_family = {}      # rec global -> family global
        self.stats = dict(nodes=0, subst=0, whnf=0, unfold=0, conv=0, conv_ptr=0,
                          level_lenient=0, iota=0, beta=0)
        self.memo_sub = {}
        self.memo_conv = set()
        self.memo_whnf = {}
        self.native = None
        self.memo_nf = {}
        self.strict = False

    def tick(self, n=1):
        self.fuel -= n
        if self.fuel < 0:
            raise Exhausted()

    def mk(self, tag, a=None, b=None, x=None):
        key = (tag, id(a) if isinstance(a, N) else a, id(b) if isinstance(b, N) else b, x)
        n = self.table.get(key)
        if n is not None:
            return n
        self.tick()
        self.stats['nodes'] += 1
        n = N()
        n.tag, n.a, n.b, n.x = tag, a, b, x
        if tag == 'V':
            n.fv = a
        elif tag in ('P', 'L'):
            n.fv = max(a.fv, b.fv - 1)
        elif tag == 'A':
            n.fv = max(a.fv, b.fv)
        else:
            n.fv = 0
        self.table[key] = n
        return n

    # -------------------------------------------- lift / substitute
    def lift(self, t, k, c=0):
        if k == 0 or t.fv <= c:
            return t
        key = ('l', id(t), k, c)
        r = self.memo_sub.get(key)
        if r is not None:
            return r
        self.tick()
        self.stats['subst'] += 1
        tag = t.tag
        if tag == 'V':
            r = self.mk('V', t.a + k)
        elif tag in ('P', 'L'):
            r = self.mk(tag, self.lift(t.a, k, c), self.lift(t.b, k, c + 1), t.x)
        else:  # app: no new redex can appear by lifting
            r = self.mk('A', self.lift(t.a, k, c), self.lift(t.b, k, c), t.x)
        self.memo_sub[key] = r
        return r

    def subst(self, t, v, c=0):
        """Replace index c+1 by v (lifted by c), decrement higher; renormalize."""
        if t.fv <= c:
            return t
        key = ('s', id(t), id(v), c)
        r = self.memo_sub.get(key)
        if r is not None:
            return r
        self.tick()
        self.stats['subst'] += 1
        tag = t.tag
        if tag == 'V':
            if t.a == c + 1:
                r = self.lift(v, c)
            else:
                r = self.mk('V', t.a - 1 if t.a > c + 1 else t.a)
        elif tag in ('P', 'L'):
            r = self.mk(tag, self.subst(t.a, v, c), self.subst(t.b, v, c + 1), t.x)
        else:
            r = self.app(self.subst(t.a, v, c), self.subst(t.b, v, c), t.x)
        self.memo_sub[key] = r
        return r

    # -------------------------------------------- application with beta/iota
    def spine(self, t):
        args = []
        while t.tag == 'A':
            args.append((t.b, t.x))
            t = t.a
        args.reverse()
        return t, args

    def app(self, f, x, proof=False):
        if f.tag == 'L':
            self.stats['beta'] += 1
            return self.subst(f.b, x)
        t = self.mk('A', f, x, proof)
        return self.try_iota(t, force=False)

    def try_iota(self, t, force):
        head, args = self.spine(t)
        if head.tag != 'R':
            return t
        fam = head.a
        ctors = self.family_ctors.get(fam, [])
        need = 1 + len(ctors) + 1
        if len(args) < need:
            return t
        major = args[need - 1][0]
        if force:
            major = self.nf(major) if self.strict else self.whnf(major)
        mh, margs = self.spine(major)
        if mh.tag != 'K':
            return t
        info = self.ctor_info[mh.a]
        if len(margs) != info[2]:
            return t
        self.stats['iota'] += 1
        minor = args[1 + info[1]][0]
        r = minor
        for a, p in margs:
            r = self.app(r, a, p)
        for j in info[3]:
            ih = head
            for a, p in args[:need - 1]:
                ih = self.app(ih, a, p)
            ih = self.app(ih, margs[j][0])
            r = self.app(r, ih)
        for a, p in args[need:]:
            r = self.app(r, a, p)
        return r

    # -------------------------------------------- lazy whnf and conversion
    def unfold_head(self, t):
        """One delta step at the head, or None."""
        head, args = self.spine(t)
        if head.tag != 'C':
            return None
        value, _type, kind = self.globals[head.a - 1]
        if kind not in ('def', 'thm'):
            return None
        self.stats['unfold'] += 1
        r = value
        for a, p in args:
            r = self.app(r, a, p)
        return r

    def whnf(self, t):
        if self.mode == 'eager':
            return t
        r = self.memo_whnf.get(id(t))
        if r is not None:
            return r
        orig = t
        while True:
            self.tick()
            self.stats['whnf'] += 1
            u = self.unfold_head(t)
            if u is not None:
                t = u
                continue
            head, args = self.spine(t)
            if head.tag == 'R':
                u = self.try_iota(t, force=True)
                if u is not t:
                    t = u
                    continue
            break
        self.memo_whnf[id(orig)] = t
        return t

    def nf(self, t):
        """Strong normal form, memoized per hash-consed node (call by need)."""
        r = self.memo_nf.get(id(t))
        if r is not None:
            return r
        w = self.whnf(t)
        if w.tag == 'A':
            r = self.app(self.nf(w.a), self.nf(w.b), w.x)
            if r is not w:
                r = self.nf(r)
        elif w.tag in ('P', 'L'):
            r = self.mk(w.tag, self.nf(w.a), self.nf(w.b), w.x)
        else:
            r = w
        self.memo_nf[id(t)] = r
        self.memo_nf[id(r)] = r
        return r

    def resolve(self, t):
        """Constant naming an inductive/ctor/rec -> the native node."""
        while t.tag == 'C':
            value, _ty, kind = self.globals[t.a - 1]
            t = value
        return t

    def conv(self, a, b):
        self.stats['conv'] += 1
        if a is b:
            self.stats['conv_ptr'] += 1
            return True
        key = (id(a), id(b))
        if key in self.memo_conv:
            return True
        ok = self.conv_core(a, b)
        if ok:
            self.memo_conv.add(key)
        return ok

    def same_shape(self, a, b):
        if a.tag != b.tag:
            return None
        if a.tag == 'S':
            if a.a == b.a:
                return True
            if isinstance(a.a, int) and isinstance(b.a, int):
                return False
            self.stats['level_lenient'] += 1
            return True
        if a.tag in ('V', 'C', 'I', 'K', 'R'):
            return a.a == b.a
        if a.tag in ('P', 'L'):
            return self.conv(a.a, b.a) and self.conv(a.b, b.b)
        return None

    def conv_core(self, a, b):
        self.tick()
        s = self.same_shape(a, b)
        if s is True:
            return True
        if a.tag == 'A' and b.tag == 'A':
            ha, xa = self.spine(a)
            hb, xb = self.spine(b)
            if len(xa) == len(xb) and self.same_shape(ha, hb) is True:
                if all(pa and pb or self.conv(u, v) for (u, pa), (v, pb) in zip(xa, xb)):
                    return True
        if self.mode == 'eager':
            return self.eta_conv(a, b)
        # Lazy delta: unfold the side with the later head constant first.
        ha, _ = self.spine(a)
        hb, _ = self.spine(b)
        ia = ha.a if ha.tag == 'C' and self.globals[ha.a - 1][2] in ('def', 'thm') else 0
        ib = hb.a if hb.tag == 'C' and self.globals[hb.a - 1][2] in ('def', 'thm') else 0
        if ia or ib:
            if ia >= ib:
                return self.conv(self.unfold_head(a), b)
            return self.conv(a, self.unfold_head(b))
        wa, wb = self.whnf(a), self.whnf(b)
        if wa is not a or wb is not b:
            return self.conv(wa, wb)
        return self.eta_conv(a, b)

    def eta_conv(self, a, b):
        if a.tag == 'L' and b.tag != 'L':
            return self.conv(a.b, self.app(self.lift(b, 1), self.mk('V', 1)))
        if b.tag == 'L' and a.tag != 'L':
            return self.conv(self.app(self.lift(a, 1), self.mk('V', 1)), b.b)
        return False

    def as_pi(self, t):
        t = self.whnf(t)
        if t.tag != 'P':
            raise Reject('not a function type')
        return t

    def as_sort(self, t):
        t = self.whnf(t)
        if t.tag != 'S':
            raise Reject('not a sort')
        return t.a

    # -------------------------------------------- the action machine
    def run(self, words):
        count = words[0]
        acts = words[1:1 + 2 * count]
        pc = 0
        stack = []
        ctx = []      # (domain, level, stack floor)
        n_decl = 0
        while pc < len(acts):
            op, arg = acts[pc], acts[pc + 1]
            pc += 2
            if op == 0:
                if arg < 1024:
                    lvl = arg
                else:
                    lst = []
                    while True:
                        if op != 0:
                            raise Reject('level stream')
                        if arg < 1056:
                            lst.append(arg - 1024)
                        elif arg < 1060:
                            lst.append(('var', arg - 1056))
                        elif arg == 1060:
                            lst.append(lsucc(lst.pop()))
                        elif arg in (1061, 1062):
                            y, x = lst.pop(), lst.pop()
                            lst.append(lmax(x, y) if arg == 1061 else limax(x, y))
                        elif arg == 1063:
                            break
                        op, arg = acts[pc], acts[pc + 1]
                        pc += 2
                    lvl = lst.pop()
                stack.append((self.mk('S', lvl), self.mk('S', lsucc(lvl))))
            elif op == 1:
                dom = ctx[-arg][0]
                stack.append((self.mk('V', arg), self.lift(dom, arg)))
            elif op == 2:
                value, ty, kind = self.globals[arg - 1]
                if self.mode == 'lazy' and kind in ('def', 'thm'):
                    stack.append((self.mk('C', arg), ty))
                else:
                    stack.append((value, ty))
            elif op == 3:
                dom, s = stack.pop()
                ctx.append((dom, self.as_sort(s), len(stack)))
            elif op in (4, 5):
                dom, lvl, floor = ctx.pop()
                body, bty = stack.pop()
                if len(stack) != floor:
                    raise Reject('close')
                if op == 4:
                    v = self.as_sort(bty)
                    stack.append((self.mk('P', dom, body, lvl == 0), self.mk('S', limax(lvl, v))))
                else:
                    stack.append((self.mk('L', dom, body), self.mk('P', dom, bty, lvl == 0)))
            elif op == 6:
                x, xt = stack.pop()
                f, ft = stack.pop()
                pi = self.as_pi(ft)
                if not self.conv(pi.a, xt):
                    self.last=(pi.a,xt); raise Reject('argument type')
                stack.append((self.app(f, x, pi.x), self.subst(pi.b, x)))
            elif op in (7, 8):
                n_decl += 1
                (target, tsort), (value, vtype) = stack[-2], stack[-1]
                if len(stack) != 2 or ctx:
                    raise Reject('commit shape')
                lvl = self.as_sort(tsort)
                if op == 8 and lvl != 0:
                    raise Reject('theorem not a proposition')
                kind = 'def' if op == 7 else 'thm'
                if self.native:
                    kind = {'I': 'ind', 'K': 'ctor', 'R': 'rec'}[value.tag]
                elif not self.conv(target, vtype):
                    self.last=(target,vtype); raise Reject(f'declaration {len(self.globals) + 1} failed type checking')
                g = len(self.globals) + 1
                self.globals.append((value, target, kind))
                if kind == 'ctor':
                    self.register_ctor(g, value.a, target)
                stack.clear()
                self.native = None
            elif op == 10:
                g = len(self.globals) + 1
                self.active = g
                self.family_ctors[g] = []
                self.native = True
                stack.append((self.mk('I', g), stack[-1][0]))
            elif op == 11:
                g = len(self.globals) + 1
                stack.append((self.mk('K', g), stack[-1][0]))
                self.pending = self.active
                self.native = True
            elif op == 12:
                g = len(self.globals) + 1
                self.rec_family[g] = self.active
                self.native = True
                stack.append((self.mk('R', self.active), stack[-1][0]))
            else:
                raise Reject(f'op {op}')
        return n_decl

    def register_ctor(self, g, _self, ty):
        fam = self.active
        rec, arity, t = [], 0, ty
        while True:
            t = self.whnf(t) if self.mode == 'lazy' else t
            if t.tag != 'P':
                break
            d = self.resolve(self.whnf(t.a)) if self.mode == 'lazy' else t.a
            if d.tag == 'I' and d.a == fam:
                rec.append(arity)
            arity += 1
            t = t.b
        idx = len(self.family_ctors[fam])
        self.family_ctors[fam].append(g)
        self.ctor_info[g] = (fam, idx, arity, rec)


def main():
    path = sys.argv[1]
    mode = 'lazy'
    fuel = 192_000_000
    args = sys.argv[2:]
    if '--mode' in args:
        mode = args[args.index('--mode') + 1]
    if '--strict-major' in args:
        k_strict = True
    else:
        k_strict = False
    if '--fuel' in args:
        fuel = int(args[args.index('--fuel') + 1])
    data = open(path, 'rb').read()
    words = struct.unpack(f'<{len(data) // 8}Q', data)
    k = Kernel(mode, fuel)
    k.strict = k_strict
    t0 = time.time()
    verdict = 'ok'
    try:
        n = k.run(words)
    except Exhausted:
        verdict, n = 'exhausted', len(k.globals)
    except Reject as e:
        verdict, n = f'reject: {e}', len(k.globals)
    used = fuel - k.fuel
    print(f'{mode} {verdict} decls={n} globals={len(k.globals)} fuel={used} '
          f'time={time.time() - t0:.2f}s ' + ' '.join(f'{a}={b}' for a, b in k.stats.items()))


if __name__ == '__main__':
    main()
