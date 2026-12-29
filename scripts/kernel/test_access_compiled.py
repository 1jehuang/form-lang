"""Check real entry and compiled window bodies without running the publisher."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class CompiledControls(unittest.TestCase):
    def test_lift_transfer(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, reject, sites in (
            ('Parts', 'laParts', 'LaParts', 'laParts', (
                ('y)) y', 'y)) x'), ('y)) x', 'y)) y'))),
            ('Rep', 'lamRep', 'laCopy', 'lmStep', (
                ('m b n', 'm a n'), ('m a n', 'm b n'),
                ('m b n', 'm b (succ n)'), ('m a n', 'm a (succ n)'))),
            ('Rep', 'lamRep', 'LamClear', 'lamRep', (
                ('add f i', 'add y i'), ('y z\n', 'f z\n'))),
            ('Round', 'lamRound', 'LamCopy', 'lamStay', (
                ('laView f m', 'laView f u'), ('LaSlice x b', 'LaSlice b x'),
                ('lamRam y z m', 'lamRam y z u'))),
            ('Binary', 'lamBinary', 'lamN', 'lamBinary', (
                ('d c', 'c d'), ('b) a', 'a) b'))),
            ('Little', 'lamLittle', 'lamNat', 'lamLittle', (
                ('d) c', 'c) d'),)),
        ):
            with self.subTest(owner=owner):
                self.pair('Lift' + module, proof, owner, *sites[0], more=sites[1:], reject=reject)

    def test_lift_result(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('LiftResult', 'lamResult', 'LamSame', 'm j', 'm (succ j)', reject='lamMatch')
        self.pair('LiftResult', 'lamResult', 'theorem lamResult', 'm (add y i)', 'u (add y i)')
        # Abstract the fixed addresses in the retained declaration, then
        # specialize it back at the real addresses in the full result proof.
        for owner, params, expected, sites in (
            ('LamFile', 'lamA lamB lamC',
             'And (GbAt zero h l) (And (GbAt lamA (siJoin b c) l) (And (GbAt lamB r l) (GbAt lamC d l)))',
             (('siJoin b c', 'siJoin c b'), ('lamB r', 'lamC r'), ('lamC d', 'lamB d'))),
            ('LamText', 'gePC geRX',
             'And (GbAt geRX b u) (And (GbAt gePC c u) (forall (j : Nat), SrOutside j geRX (siLength b) -> '
             'SrOutside j gePC (siLength c) -> Eq Nat (u j) (m j)))',
             (('gePC c', 'geRX c'), ('geRX b u', 'geRX b m'))),
            ('LamZero', 'geBss geEnd',
             'forall (j : Nat), Le geBss j -> Lt j geEnd -> Eq Nat (m j) zero',
             (('Lt j geEnd', 'Lt j geBss'), ('Le geBss j', 'Lt geBss j'))),
        ):
            with self.subTest(owner=owner):
                self.pair('LiftResult', 'lamResult', owner, *sites[0], more=sites[1:],
                          factory=(f'({params} : Nat)', expected))

    def test_latch_frames(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, consumer, sites in (
            ('Return', 'layLeave', 'sxDispatch', 'lybFrame', (
                ('me_l (fun (x : Nat) (r : SpMap) => r eight',
                 'me_l (fun (x : Nat) (r : SpMap) => r seven'),
                ('(swAdd (r eight) eight)) eight w', '(swAdd (r eight) four)) eight w'),
                ('eight)) eight w', 'eight)) eight ip'))),
            ('Return', 'layLeave', 'sxDispatch', 'lybPop', (
                ('me_t (fun (x : Nat) (r : SpMap) => r seven',
                 'me_t (fun (x : Nat) (r : SpMap) => r eight'),
                ('eight)) zero w no no', 'eight)) zero ip no no'))),
            ('Return', 'layLeave', 'laxWord', 'layLeave', (
                ('g i) eight', 'g i) four'), ('g i) eight', 'g (succ i)) eight'))),
            ('Gap', 'laxFlip', 'LaxGap', 'laxFlip', (
                ('Lt i n', 'Lt i z'), ('i) y z', 'i) y n'))),
            ('Save', 'laySave', 'laxSave', 'laxUpdate', (
                ('eight v', 'four v'), ('g i)', 'g (succ i))'))),
            ('Address', 'laxAddress', 'sxSlot', 'laxAddress', (
                ('eight) x', 'eight) (succ x)'), ('r eight', 'r seven'))),
            ('Read', 'layDword', 'sxDispatch', 'layDword', (
                ('me_4 sxData zero', 'me_8 sxData zero'),)),
            ('Compare', 'layJ', 'sxDispatch', 'layJ', (('=> notB z))', '=> z))'),)),
            ('Compare', 'layI', 'sxDispatch', 'layI', (('=> z))', '=> notB z))'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Latch' + module, proof, owner, *sites[0], more=sites[1:],
                          reject=consumer)

    def test_latch_raw(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, consumer, sites in (
            ('Device', 'lazRaw', 'lazDev', 'lazRaw', (
                ('laxRCX r', 'r'), ('succ a', 'a'), ('frRet ip j', 'frRet ip a'))),
            ('Device', 'lazRaw', 'laxBulk', 'laxREPDone', (
                ('(r three) (r four)', '(r four) (r three)'), ('(r one)', '(r two)'))),
            ('Device', 'lazRaw', 'laCopy', 'laxREPDone', (
                ('srStore m b', 'srStore m a'), ('srLoad m a', 'srLoad m b'))),
            ('Pop', 'lazRawRun', 'lazReturn', 'lazRawRun', (
                ('frPop (laxShift', 'frPop (laxRCX'), ('seven g', 'eight g'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Latch' + module, proof, owner, *sites[0], more=sites[1:],
                          reject=consumer)

    def test_lodge_moves(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('LodgeOne', 'lodOne', 'LodCall', 'so_C raw', 'so_C p',
                  more=(('so_V ib58', 'so_V ib60'),), reject='lodPush')
        self.pair('LockFour', 'lokFour', 'LodExit', 'so_l one', 'so_l zero', reject='lokExit')
        self.pair('LockFour', 'lokFour', 'theorem lokTicks', 'iba3 three', 'iba3 two',
                  reject='lokTicks')
        self.pair('LockFour', 'lokFour', 'theorem lokFour', 'move3 move4 back',
                  'move3 move3 back', more=(('let stack := cons j l', 'let stack := l'),
                                            ('p a ib94 zero', 'p a ib74 zero')))

    def test_lodge_operands(self):
        (self.work / 'ElfPayload.form').touch()
        # Factor one actual operand before slicing. Check the entire wired root
        # and reject at the scalar wire before unfolding machine continuations.
        for module, owner, context, old, new in (
            ('LodgeBook', 'LodSource', 'so_p @', 'four', 'ib0c'),
            ('LodgeBook', 'LodPlace', 'so_p @', 'ib0c', 'four'),
            ('LodgeBook', 'LodSize', 'so_p @', 'ib10', 'ib0c'),
            ('LodgeBook', 'LodTurn', 'so_c @', 'ib20', 'ib10'),
            ('LodgeBook', 'LodTurn', 'so_J @', 'loop', 'succ loop'),
            ('LodgeBook', 'lodStep', 'add d @', 'ib20', 'ib10'),
            ('LodgePrepare', 'lodPC', 'add p @', 'ib1f', 'ib20'),
            ('LodgePrepare', 'lodState', 'ip (add p @)', 'ib15', 'ib11'),
            ('LodgeOne', 'theorem lodOne', 'j @ saved', 'ib18', 'ib11'),
            ('LodgeOne', 'theorem lodOne', 'args j @', 'seven', 'six'),
            ('LodgeFit', 'theorem lodBound', 'ldfShift @ x', 'f', 'succ f'),
            ('LodgeBook', 'LodStart', 'so_c @', 'ib34', 'ib54'),
            ('LockBase', 'LokDone', 'u w) @', 'iba6', 'iba3'),
            ('LockBase', 'LokTickets', '@ lamB', 'ib74', 'ib54'),
            ('LockFour', 'theorem lokFour', 'let bp := laxWord g m @', 'ib0f', 'ib10'),
        ):
            with self.subTest(owner=owner, context=context):
                root, proof = ('LockFour', 'lokFour') if module.startswith('Lock') or owner == 'LodStart' else ('LodgeOne', 'lodOne')
                path = self.work / f'{module}.form'
                source = path.read_text()
                prefix = owner if owner.startswith('theorem ') else 'def ' + owner
                [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                          if d.startswith(prefix + ' ')]
                site = context.replace('@', old)
                self.assertEqual(decl.count(site), 1)
                arg = old if old in ('loop', 'f') else 'i'
                helper = f'def ldcArg ({arg} : Nat) : Nat := {old}\n\n'
                wired = decl.replace(site, context.replace('@', f'(ldcArg {old})'))
                path.write_text(source.replace(decl, helper + wired))
                try:
                    self.pair(root, proof, 'ldcArg', ':= ' + old, ':= ' + new,
                              factory=('', old))
                finally:
                    path.write_text(source)

    def test_launch_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, consumer, sites in (
            ('Back', 'lhCall', 'theorem lhCall', 'lhCall', (
                ('jxBack (alBits 0x4094fb)', 'jxBack (alBits 0x4094f6)'),
                ('0x6f1)', '0x6f0)'), ('ibf9 ibff ibff lhbYes', 'ibf9 ibff ib00 lhbYes'))),
            ('Skip', 'lhBadJump', 'theorem lhBadJump', 'lhBadJump', (
                ('jxLong (alBits 0x40948e)', 'jxLong (alBits 0x409488)'),
                ('0xcb)', '0xcc)'))),
            ('Seat', 'lmSeat', 'theorem lmSeat', 'lmSeat', (('jxSum (alBits 0x401000)', 'jxSum (alBits 0x400000)'),)),
            ('Slot', 'lmOpen', 'lhQ', 'lmOpen', (('0x1df0', '0x1df1'),)),
            ('Raw', 'lmDest', 'lhRaw', 'lmOrd', (('0x1c5d', '0x1c5c'),)),
            ('Fit', 'lmResume', 'theorem lhFit', 'lhFit', (('gufWidth swWidth', 'gufWidth eight'),)),
            ('Merge', 'lmMerge', 'theorem lmMerge', 'lmMerge', (
                ('jxSum p j', 'jxSum p n'), ('jxSum d n', 'jxSum d j'),
                ('slabMerge left right', 'slabMerge right left'))),
            ('Read', 'lhGet', 'theorem lhGet', 'lhGet', (
                ('phhGet lhBase i s t p n', 'phhGet lhBase i s t n p'),
                ('phhGet lhBase i s t p n', 'phhGet lhBase i s t p (succ n)'))),
            ('Lookup', 'lhTarget', 'theorem lhTarget', 'lhTarget', (
                ('ewTarget i s t', 'ewTarget i t s'), ('x p n lhBase', 'x p (succ n) lhBase'),
                ('ewlCount a', 'ewlCount b'))),
            ('Op', 'lhResolve', 'theorem lhResolve', 'lhResolve', (
                ('(fn b) u calc', '(fn a) u calc'), ('(fn b) u calc', '(fn b) j calc'),
                ('(fn b) u calc', '(fn b) ib70 calc'), ('(fn b) u calc', '(fn ib70) u calc'))),
            ('Tail', 'lhNext', 'theorem lhNext', 'lhNext', (
                ('p n one (siLength bs)', 'p n one one'),
                ('p n one (siLength bs)', 'p n (siLength bs) (siLength bs)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Launch' + module, proof, owner, *sites[0], more=sites[1:],
                          reject=consumer)

    def test_landing_bytes(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('LoadText', 'lvText', "theorem lvtThird", '@and_left R S', '@and_right R S',
                  reject='lvtThird')
        self.pair('LoadTables', 'lvTables', 'theorem lvtWord', 'm t eight', 'm t four',
                  reject='lvtWord')

    def test_landing_transfer(self):
        (self.work / 'ElfPayload.form').touch()
        # Retain both actual bindings together so swapping their roles fails.
        lift = (self.work / 'InstalledLift.form').read_text()
        here = lift.split('theorem lvHere ', 1)[1].split('theorem lvRun ', 1)[0]
        [bindings] = re.findall(r'let target := [^;]+;\s+let prior := [^;]+;', here)
        (self.work / 'LvTransfer.form').write_text(f'''import InstalledLift

def lcTransfer (y z : Nat) (m u : SpMap) (k : SpMap -> SpMap -> Prop) : Prop :=
  {bindings}
  k prior target

theorem lcHere (y z : Nat) (m u : SpMap) (k : SpMap -> SpMap -> Prop)
    (p : lcTransfer y z m u k) : k (lamRam y z m) (lamRam y z u) by term p
''')
        self.pair('LvTransfer', 'lcHere', 'lcTransfer', 'y z u;', 'y z m;',
                  more=(('y z m;', 'y z u;'),))

    def test_landing_wiring(self):
        (self.work / 'ElfPayload.form').touch()
        # Quantify payload bytes and consumers over the actual declaration body.
        # Opaque observers distinguish even fields ignored by GdLoaded, without
        # reducing the machine or needing concrete generated ELF declarations.
        source = (self.work / 'LoadBase.form').read_text()
        for owner, params, inputs, expected, sites in (
            ('LvArrival', '(geH geB geR geD : NList) (LvBoot : Slab -> SpMap -> Prop) '
             '(LamResult : NList -> NList -> NList -> NList -> NList -> SpMap -> SpMap -> Prop)',
             'geH geB geR geD LvBoot LamResult s y z m u',
             'And (LamResult geH geB (slabText s) geR geD (lamRam y z m) (lamRam y z u)) '
             '(LvBoot s (lamRam y z u))', (
                 ('LvBoot s (lamRam y z u)', 'LvBoot s (lamRam y z m)'),
                 ('z m) (lamRam', 'z u) (lamRam'), ('z u)) (LvBoot', 'z m)) (LvBoot'),
                 ('s) geR geD', 's) geD geR'))),
            ('LvBoot', '(gePC : Nat) (lvImage : Slab -> SeImage) (guConfig : Nat -> SpMap -> SpMap -> SpMap -> SpConfig) '
             '(GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
             '(RxResult : SiImage -> LrActions -> GxPublic Nat -> GxDevice -> GxInterrupt -> '
             'SpMap -> SpMap -> SpMap -> Prop) (seLink : Nat -> SeImage -> SiImage)',
             'gePC lvImage guConfig GdLoaded RxResult seLink s u',
             'let l := seLink gePC (lvImage s); '
             'forall (root : GxPublic Nat) (other : GxDevice) (send : GxInterrupt) (r w : SpMap), '
             'And (GdLoaded gePC l (guConfig zero r u w)) '
             '(RxResult l (lrActions (slabPlan s)) root other send r u w)', (
                 ('seLink gePC i', 'seLink zero i'), ('zero r u w', 'one r u w'),
                 ('zero r u w', 'zero w u r'), ('send r u w', 'send r w u'),
                 ('send r u w', 'send w u r'))),
            ('LvRun', '(LaxRoom : Nat -> Nat -> Nat -> Nat -> Prop) '
             '(LokIn : Nat -> Nat -> Nat -> Nat -> SpMap -> SpMap -> Prop) '
             '(LokOut : Nat -> Nat -> SpMap -> Prop) (lhIp : SeImage -> SpMap) '
             '(lhStep : SeImage -> GxDevice -> SpEnv -> SpStep) (laxWord : Nat -> SpMap -> SpMap) '
             '(lhQ : Nat) (iba6 : Nat) (LvFile : Slab -> Nat -> SpMap -> Prop) '
             '(LvArrival : Slab -> Nat -> Nat -> SpMap -> SpMap -> Prop) '
             '(JrMove : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
             '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig)',
             'LaxRoom LokIn LokOut lhIp lhStep laxWord lhQ iba6 LvFile LvArrival JrMove eoCfg h s',
             'let i := slabImage h; forall (other : GxDevice) (env : SpEnv) (f y z g j : Nat) '
             '(l : NList) (r m w : SpMap), LaxRoom f y z g -> LokIn f y g (lhIp i j) r m -> '
             'LvFile s f m -> (forall (b : Nat), Lt b z -> Eq Nat (m (add y b)) zero) -> '
             'forall (P : Prop), (forall (out u : SpMap), JrMove (lhStep i other env) '
             '(eoCfg lhQ (cons j l) r m w) (eoCfg j l out u w) iba6 -> '
             'LokOut g (laxWord g m ib0f) out -> LvArrival s y z m u -> P) -> P', (
                 ('LaxRoom f y z g -> LokIn f y g (lhIp i j) r m',
                  'LokIn f y g (lhIp i j) r m -> LaxRoom f y z g'),
                 ('LvFile s f m', 'LvFile h f m'), ('add y b', 'add f b'),
                 ('lhQ (cons j l)', 'j (cons j l)'), ('r m w) (eoCfg', 'w m r) (eoCfg'),
                 ('out u w)', 'out m w)'), ('w) iba6', 'w) (succ iba6)'), ('g m ib0f', 'g u ib0f'),
                 ('s y z m u', 's y z u m'))),
        ):
            with self.subTest(owner=owner):
                [decl] = [d for d in re.split(r'(?m)(?=^def )', source) if d.startswith('def ' + owner + ' ')]
                head, body = decl.split(':=', 1)
                binders = head[len('def ' + owner):].rsplit(' : ', 1)[0]
                probe = (
                    f'import InstalledLift\ndef lvBody {params}{binders} : Prop :={body}\n' +
                    f'theorem lvWire {params}{binders} (p : lvBody {inputs}) : ({expected}) by term p\n')
                names = set(re.findall(r'\(([a-zA-Z0-9]+) :', params))
                def abstract(text):
                    return re.sub(r'\b\w+\b', lambda m: 'lc' + m[0] if m[0] in names else m[0], text)
                (self.work / 'LvProbe.form').write_text(abstract(probe))
                sites = [(abstract(a), abstract(b)) for a, b in sites]
                self.pair("LvProbe", 'lvWire', 'lvBody', *sites[0], more=sites[1:])

    def test_landing_controls(self):
        for page in ("ElfPayload", "JadeSet", "HullData", "JettyDirect"):
            (self.work / (page + ".form")).touch()
        # Quantify the four missing ELF lists consistently across the closure.
        # Keep the real slab text, loader, RAM projection and guest calls intact.
        names = ('LvArrival', 'HcReady', 'lwContent', 'lwCurrent')
        args = 'lwH lwB lwR lwD'
        for module in ('LoadBase', 'InstalledHull', 'LandingArrival', 'LandingByte'):
            path = self.work / (module + '.form')
            parts = re.split(r'(?m)(?=^(?:def|theorem) )', path.read_text())
            for i, part in enumerate(parts):
                match = re.match(r'(?:def|theorem) (\w+) ', part)
                if not match or match[1] not in names:
                    continue
                body = part[match.end():]
                for name in names:
                    body = re.sub(rf'\b{name}\b', name + ' ' + args, body)
                for old, new in zip('geH geB geR geD'.split(), args.split()):
                    body = re.sub(rf'\b{old}\b', new, body)
                parts[i] = match[0] + f'({args} : NList) ' + body
            path.write_text(''.join(parts))
        for module, proof, owner, sites in (
            ('Window', 'lwPrior', 'lamRam', (
                ('avTest j z', 'avTest j y'), ('laView y m j', 'laView z m j'),
                ('m j)', 'm (succ j))'))),
            ('Input', 'lwInput', 'LokIn', (
                ('zero) one', 'zero) zero'), ('r zero', 'r one'), ('t ib10', 't ib0f'), ('LaxRegs g r', 'LaxRegs y r'),
                ('LodCore f y', 'LodCore y f'), ('laxWord g m', 'laxWord g r'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Landing' + module, proof, owner, *sites[0], more=sites[1:])

        self.pair('LandingInput', 'lwInput', 'laxWord', 'eight', 'four',
                  factory=('(srLoad : SpMap -> Nat -> Nat -> Nat)',
                           'fun (i : Nat) => srLoad m (laxSlot g i) eight'))
        # Check each argument symbolically before a mismatch can unfold the
        # entire boot trace. The positive root uses the factored argument.
        for module, proof, owner, context, args, old, new in (
            ('LoadBase', 'lwTables', 'LvBoot', 'guConfig zero r @ w', 'u w', 'u', 'w'),
            ('LoadBase', 'lwTables', 'LvBoot', 'send @ u w', 'r w', 'r', 'w'),
            ('LandingArrival', 'lwContent', 'lwContent', 'a := lamRam y z @;', 'm u', 'm', 'u'),
            ('LandingArrival', 'lwContent', 'lwContent', 'b := lamRam y z @;', 'm u', 'u', 'm'),
            ('LandingByte', 'lwCurrent', 'lwCurrent', 'point @)', 'j', 'j', 'succ j'),
            ('LandingByte', 'lwCurrent', 'lwCurrent', 'q := lamRam y z @;', 'm u', 'u', 'm'),
            ('LandingEntry', 'lwTables', 'lwTables', 'boot root other send @ w', 'r w', 'r', 'w'),
            ('LandingEntry', 'lwTables', 'lwTables', 'rxAt41 u @ w', 'm w', 'm', 'w'),
        ):
            with self.subTest(proof=proof, context=context):
                path = self.work / (module + '.form')
                source = path.read_text()
                [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                          if d.startswith(('def ' + owner + ' ', 'theorem ' + owner + ' '))]
                kind = 'Nat' if args == 'j' else 'SpMap'
                params = f' ({args} : {kind})' if args else ''
                helper = f'def lwArg{params} : {kind} := {old}\n\n'
                site = context.replace('@', old)
                self.assertEqual(decl.count(site), 1)
                call = f'(lwArg {args})' if args else 'lwArg'
                wired = decl.replace(site, context.replace('@', call))
                path.write_text(source.replace(decl, helper + wired))
                try:
                    root = 'LandingEntry' if proof == 'lwTables' else module
                    self.pair(root, proof, 'lwArg', ':= ' + old, ':= ' + new, factory=('', old))
                finally:
                    path.write_text(source)

    def test_mapped_walk_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Concrete mismatches unfold the address arithmetic or the whole walk
        # to exhaustion. Check the real specialization in each positive root.
        wires = {
            'maFlat': ('(gjHigh : Nat) (leb : Nat -> Nat -> Bit) (natSub : Nat -> Nat -> Nat)',
                       'pick Nat (leb gjHigh a) (natSub a gjHigh) a'),
            'maResolve': ('(awNoCreate : Nat -> AvMem -> Nat -> Nat) (alLit : W64 -> Nat) (aiBase maOffset maFlat : Nat -> Nat) '
                          '(adRegion : Nat -> Bit) (awFrame : (W64 -> Nat) -> Nat -> Nat) (add : Nat -> Nat -> Nat)',
                          'pick Nat (adRegion a) (add (awFrame alLit (f (awNoCreate r f (aiBase a)) zero)) '
                          '(maOffset a)) (maFlat a)'),
            'maRead': ('(maReal : Nat -> SpMap -> SpMap)', 'fun (a : Nat) => m (maReal r m a)'),
            'maEye': ('(maReal : Nat -> SpMap -> SpMap) (beq : Nat -> Nat -> Bit) (andB : Bit -> Bit -> Bit)',
                      'fun (j : Nat) => andB (v (maReal r m j)) (beq (maReal r m j) (maReal r u j))'),
            'maKernel': ('(gjKernel : Nat -> Nat -> Nat -> Bit -> Nat -> Nat -> Bit) (gjHigh gjPages gjRw : Nat)',
                         'gjKernel gjHigh gjPages gjRw w a n'),
            'maPay': ('(andB orB : Bit -> Bit -> Bit) (maKernel : Bit -> Nat -> Nat -> Bit) '
                      '(gmQuery : Nat -> AvMem -> Ao) '
                      '(maTable : LoView -> SpMap -> AvMem) (maPublic : LoView -> Nat -> SpMap -> LoView) '
                      '(abCheck : Ao -> Bit -> Nat -> Nat -> Bit) (lguardSpan : LoView -> Nat -> Nat -> Bit)',
                      'andB (orB (maKernel w a n) (abCheck (gmQuery r (maTable v m)) w a n)) '
                      '(lguardSpan (maPublic v r m) a n)'),
            'maSeen': ('(andB : Bit -> Bit -> Bit) (gjHigh gjPages : Nat) (leb avTest : Nat -> Nat -> Bit) (maFlat : Nat -> Nat)',
                       'fun (a : Nat) => andB (leb gjHigh a) (andB (avTest (maFlat a) gjPages) (v (maFlat a)))'),
            'maPublic': ('(maGuess : LoView -> Nat -> SpMap -> SpMap)',
                         'fun (a : Nat) => v (maGuess v r m a)'),
        }
        for module, proof, owner, sites in (
            ('Low', 'maLow', 'maFlat', (
                ('gjHigh) a', 'gjHigh) zero'),)),
            ('High', 'maAlias', 'maFlat', (
                ('natSub a gjHigh', 'a'),)),
            ('Low', 'maLow', 'maResolve', (
                ('aiBase a', 'a'), ('f slot zero', 'f slot one'),
                ('awFrame alLit (f slot zero)', 'f slot zero'), ('maOffset a', 'a'))),
            ('Public', 'maVirtual', 'maRead', (
                ('maReal r m a', 'a'),)),
            ('Public', 'maVirtual', 'maEye', (
                ('v (maReal r m j)', 'v j'), ('maReal r u j', 'maReal r m j'))),
            ('Rights', 'maSafe', 'maKernel', (
                ('gjRw w', 'zero w'), ('w a n', 'w a one'))),
            ('Rights', 'maSafe', 'maPay', (
                ('maKernel w a n', 'maKernel w a one'),
                ('m)) w a n', 'm)) w a one'), ('m) a n', 'm) a one'),
                ('andB', 'orB'))),
            ('Equal', 'maCommon', 'maSeen', (
                ('leb gjHigh a', 'yes'), ('avTest (maFlat a) gjPages', 'yes'),
                ('v (maFlat a)', 'v a'))),
            ('Equal', 'maCommon', 'maPublic', (
                ('maGuess v r m a', 'a'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Map' + module, proof, owner, *sites[0], more=sites[1:],
                          factory=wires.get(owner))

        self.pair('MapEqual', 'maCommon', 'gmPeek', 'eight', 'seven', reject='gmrPeek')
        self.pair('MapEqual', 'maCommon', 'gmRead', 'eight', 'seven', reject='gmPeeks')

    def test_mapped_scatter_controls(self):
        for module, proof, owner, reject, sites in (
            ('Last', 'mbLast', 'mbScatter', 'mbLast', (
                # On an alias, retaining the prior byte loses the last writer.
                ('out j', 'prior (loc j)'), ('out j', 'out (loc j)'),
                ('loc j', 'j'), ('add a i', 'add a (succ i)'))),
            ('Writer', 'mbWriter', 'mbScatter', 'mbWriter', (
                # Empty span must preserve memory, not expose the output map.
                ('SpMap) m (fun', 'SpMap) out (fun'),
                ('upd prior', 'upd m'), ('out j', 'out a'))),
            ('Move', 'mbFrom', 'MbFinal', 'mbFrom', (
                ('Lt i j', 'Lt j i'), ('Lt j k', 'Lt j i'))),
            ('Move', 'mbDirect', 'MbFinal', 'mbFrom', (
                ('Lt i k', 'Le i k'), ('loc (add a j)', 'loc j'))),
            ('Same', 'mbSame', 'mbScatter', 'mbSame', (
                ('out j', 'out (succ j)'), ('loc j', 'loc a'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Mesh' + module, proof, owner, *sites[0], more=sites[1:], reject=reject)

    def test_mapped_scatter_views(self):
        # Direct mismatches unfold the page walk past the checker budget.
        self.pair('MeshTwins', 'mbTwin', 'maEye', 'maReal r u j', 'maReal r m j',
                  ('(maReal : Nat -> SpMap -> SpMap)',
                   'fun (j : Nat) => andB (v (maReal r m j)) (beq (maReal r m j) (maReal r u j))'),
                  more=(('v (maReal r m j)', 'v j'),))
        self.pair("MeshPass", "mbPermit", "MaSpan", "m w", "m no",
                  ("(MaGrant : LoView -> Nat -> SpMap -> Bit -> Nat -> Prop)",
                   "forall (i : Nat), Lt i n -> MaGrant v r m w (add a i)"),
                  more=(("m w", "m yes"), ("add a i", "i"), ("Lt i n", "Lt i a")))

    def test_mapped_issue(self):
        # Direct mismatches on the walk and machine exhaust normalization.
        # Specialize each symbolic body back to its original dependencies in
        # the checked production closure, then reject miswiring at yqWire.
        # The factory uses the result as an Eq argument. Group the arrow type.
        base = self.work / "MirrorBase.form"
        base.write_text(base.read_text().replace(": SpTick -> SpTick :=", ": (SpTick -> SpTick) :="))
        for module, proof, owner, factory, sites in (
            ('MirrorRAM', 'mdRead', 'mdInput',
             ('(maRead : Nat -> SpMap -> SpMap) (mdPut : SpMap -> SpConfig -> SpConfig)',
              'mdPut (maRead r (gaRam c)) c'), (
                ('maRead r', 'maRead zero'), ('maRead r (gaRam c)', 'gaRam c'))),
            ('MirrorExact', 'mdExact', 'mdPack',
             ('(mdOut : Nat -> SpMap -> GvAsk -> Bit -> SpConfig -> SpConfig)',
              'spTickRec (fun (x : SpTick) => SpTick) spIdle (fun (b : Bit) (t : MeTag) (a : NList) '
              '(k : Nat) (d : SpConfig) => spEdge b t a k (mdOut r m q pass d))'), (
                ('spEdge b', 'spEdge yes'), ('a k (mdOut', 'a zero (mdOut'),
                ('q pass d', 'q yes d'), ('mdOut r', 'mdOut zero'))),
            ('MirrorAllow', 'mdFull', 'mdLock', None, (
                ('=> p c', '=> p x'),)),
            ('MirrorExact', 'mdExact', 'mdAsk',
             ('(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
              '(gePC : Nat) (mdInput : Nat -> SpConfig -> SpConfig)',
              'fun (c : SpConfig) => vsProbe d gePC dev irq send (mdInput (gxPublic Nat root c) c)'), (
                ('vsProbe d gePC', 'vsProbe d zero'),)),
            ('MirrorMeter', 'mdMeter', 'mdRun',
             ('(mdIssue : DdFetch -> SxPermit -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> Nat '
              '-> SpStep) (mdInput : Nat -> SpConfig -> SpConfig)',
              'fun (c : SpConfig) => mdIssue d p dev irq send (gxPublic Nat root c) c'), (
                ('mdIssue d', 'mdIssue (fun (b : Nat) => d zero)'),
                ('d p dev', 'd (fun (x : SpConfig) => p (mdInput zero x)) dev'),
                ('p dev irq', 'p (fun (pc : Nat) => dev zero) irq'),
                ('dev irq send', 'dev (fun (x : SpConfig) => no) send'),
                ('irq send', 'irq (fun (pc : Nat) => send zero)'),
                ('gxPublic Nat root c', 'zero'), ('root c) c', 'root c) (mdInput zero c)'))),
            ('MirrorMeter', 'mdMeter', 'mdIssue',
             ('(gePC : Nat) (vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt '
              '-> GvProbe) (mdPack : Nat -> SpMap -> GvAsk -> Bit -> SpTick -> SpTick) (gvPass : '
              'SxPermit -> SpConfig -> GvAsk -> Bit) (mdLock : SxPermit -> SpConfig -> SxPermit) '
              '(ddStream : DdFetch -> Nat -> SxPermit -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt '
              '-> SpStep) (mdInput : Nat -> SpConfig -> SpConfig)',
              'let x := mdInput r c; let q := vsProbe d gePC dev irq send x; mdPack r (gaRam c) q '
              '(gvPass p c q) (ddStream d gePC (mdLock p c) dev irq send x)'), (
                ('gvPass p c', 'gvPass p x'), ('mdLock p c', 'mdLock p x'),
                ('irq send x)', 'irq send c)'))),
            ('MirrorMeter', 'mdMeter', 'mdLedger',
             ('(gePC : Nat) (mdInput : Nat -> SpConfig -> SpConfig) (gvInspect : SxCode -> '
              'GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) (trMachine : Nat -> SiImage '
              '-> LrActions -> SxPermit -> SpEval -> (SpConfig -> Bit) -> SpEnv -> SpStep) (gxRaw : '
              'SxPermit -> GxDevice -> SpEval) (gxEnv : SxPermit -> GxInterrupt -> SpEnv) (mdLock : '
              'SxPermit -> SpConfig -> SxPermit) (mdPack : Nat -> SpMap -> GvAsk -> Bit -> SpTick -> '
              'SpTick)',
              'fun (c : SpConfig) => let r := gxPublic Nat root c; let x := mdInput r c; let q := '
              'gvInspect (siCode l) dev irq send x; let g := mdLock p c; mdPack r (gaRam c) q (gvPass '
              'p c q) (trMachine gePC l plan g (gxRaw g dev) irq (gxEnv g send) x)'), (
                ('gxRaw g dev', 'gxRaw p dev'), ('gxEnv g send', 'gxEnv p send'))),
            ('MatchStep', 'mcStep', 'theorem mcStep', None, (
                ('device pc stack r w', 'device pc stack r m'),
                ('send pc stack r w', 'send pc stack r m'),
                ('gxRaw d device) c);', 'gxRaw p device) c);'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], more=sites[1:], factory=factory)

    def test_mapped_pair_controls(self):
        # Keep the two physical stores independent even when their public views agree.
        for module, proof, owner, factory, sites in (
            ('MistRaw', 'miLow', 'miRaw',
             ('(gvLinked : Nat -> SiImage -> SxPermit -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
              'SpStep) (maGate : LoView -> Nat -> SpMap -> SxPermit) (gePC : Nat)',
              'gvLinked gePC l (maGate v r m) dev (gxPublic Bit en) send'), (
                ('gePC l', 'zero l'), ('v r m', 'v zero m'))),
            ('MistOut', 'miOut', 'mdOut',
             ('(mdPut : SpMap -> SpConfig -> SpConfig) (mbWrite : Nat -> SpMap -> SpMap -> GvAsk -> '
              'SpMap) (gaRam : SpConfig -> SpMap)',
              'mdPut (pick SpMap pass (mbWrite r m (gaRam d) q) m) d'), (
                ('SpMap pass', 'SpMap yes'), ('SpMap pass', 'SpMap no'),
                ('mbWrite r m', 'mbWrite zero m'), ('(gaRam d) q', 'm q'),
                ('q) m)', 'q) (gaRam d))'))),
            ('MistStep', 'miDec', 'mdInput',
             ('(mdPut : SpMap -> SpConfig -> SpConfig) (maRead : Nat -> SpMap -> SpMap)',
              'mdPut (maRead r (gaRam c)) c'), (
                ('maRead r', 'maRead zero'), ('(maRead r (gaRam c))', '(gaRam c)'))),
            ('MistStep', 'miAskEq', 'mdAsk',
             ('(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
              '(mdInput : Nat -> SpConfig -> SpConfig) (gePC : Nat)',
              'fun (c : SpConfig) => vsProbe d gePC dev irq send (mdInput (gxPublic Nat root c) c)'), (
                ('gePC dev', 'zero dev'), ('(gxPublic Nat root c)', 'zero'),
                ('(mdInput (gxPublic Nat root c) c)', 'c'))),
            ('MistGate', 'miGate', 'mdGate',
             ('(maPay : LoView -> Nat -> SpMap -> Bit -> Nat -> Nat -> Bit) (gaRam : SpConfig -> SpMap)',
              'fun (c : SpConfig) => maPay v (gxPublic Nat root c) (gaRam c)'), (
                ('(gxPublic Nat root c)', 'zero'), ('(gxPublic Nat root c)', '(gaRam c zero)'))),
            ('MistStep', 'miStep', 'miView',
             ('(mdPack : Nat -> SpMap -> GvAsk -> Bit -> SpTick -> SpTick) (miAllow : LoView -> Nat -> '
              'SpMap -> SpConfig -> GvAsk -> Bit) (miAsk : SiImage -> GxDevice -> GxPublic Bit -> '
              'GxInterrupt -> GvProbe) (miRaw : SiImage -> LoView -> GxDevice -> GxPublic Bit -> '
              'GxInterrupt -> Nat -> SpMap -> SpStep)',
              'let a := miAsk l dev en send x; mdPack r m a (miAllow v r m x a) (miRaw l v dev en send r '
              'm x)'), (
                ('mdPack r m', 'mdPack r (gaRam x)'), ('miAllow v r m', 'miAllow v zero m'))),
            ('MarchTwin', 'mkLo', 'spStream', None, (
                ('join c b t', 'join c b me_i'), ('(r d)', '(r c)'), ('a k (r d)', 'a zero (r d)'))),
            ('MarchPair', 'mkMatching', 'mdRun',
             ('(mdIssue : DdFetch -> SxPermit -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> Nat -> '
              'SpConfig -> SpTick)',
              'fun (c : SpConfig) => mdIssue d p dev irq send (gxPublic Nat root c) c'), (
                ('(gxPublic Nat root c)', 'zero'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], factory=factory, more=sites[1:])

    def test_mapped_cost_controls(self):
        for module, proof, owner, reject, sites in (
            ('Ordinary', 'moOrd', 'sxOn', 'moOrd', (
                ('loc x r', 'loc x m'), ('s k zero', 's zero zero'),
                ('no yes no', 'no no no'), ('permit c p t k', 'permit c x t k'),
                ('srStore m p', 'srStore m x'), ('meWrite t k', 'meWrite t x'),
                ('world) k dest', 'world) x dest'))),
            ('Use', 'moUse', 'gxUse', 'gxDenied', (
                ('t src dst k', 't dst src k'), ('m t dst k', 'm t src k'),
                ('m t dst k', 'm t dst zero'), ('zero zero no', 'k zero no'),
                ('no yes no', 'no no no'))),
            ('Raw', 'moRaw', 'siRaw', 'moRaw', (
                ('zero zero no', 'one zero no'), ('no yes no', 'no no no'))),
            ('Arrival', 'moIrq', 'gxDeliver', 'miLift', (
                ('a k (spconfig', 'a dest (spconfig'), ('fault fault', 'fault no'))),
            ('Arrival', 'moIrq', 'gxEnv', 'moIrq', (
                ('send pc stack r w', 'send pc stack w r'),)),
            ('Transfer', 'moSync', 'szSync', 'moSync', (
                ('a k (spAdvance', 'a d (spAdvance'),)),
            ('Step', 'moStep', 'gvInspect', 'moStep', (
                ('irq c', 'bad'), ('GvAsk stop', 'GvAsk bad'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Mote' + module, proof, owner, *sites[0], more=sites[1:], reject=reject)

    def test_mapped_commit_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Group arrow results as one Eq argument for quay_factory.
        for module, signature in (('MeshBase', 'GvAsk -> SpMap'), ('MirrorBase', 'SpTick -> SpTick')):
            path = self.work / (module + '.form')
            text = path.read_text()
            site = f' : {signature} :='
            self.assertEqual(text.count(site), 1)
            path.write_text(text.replace(site, f' : ({signature}) :='))
        # Keep the full proof slice, but compare expensive wiring at symbolic callees.
        factories = {
            'MnStore': (
                '(maReal : Nat -> SpMap -> SpMap) (mnAfter : Nat -> SpMap -> Nat -> Nat -> Nat -> SpMap) '
                '(mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> SpMap) '
                '(MnOnly : SpMap -> SpMap -> SpMap -> SpMap -> Nat -> Nat -> Prop)',
                'let loc := maReal r m; let out := mnAfter r m d n x; '
                'And (Eq SpMap u (mbScatter loc m out d n)) (MnOnly loc m u out d n)'),
            'mbWrite': (
                '(maReal : Nat -> SpMap -> SpMap) '
                '(mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> SpMap) (meWrite : MeTag -> Nat -> Nat)',
                'gvRec (fun (q : GvAsk) => SpMap) m (fun (tag : MeTag) (src dst k : Nat) => '
                'mbScatter (maReal r m) m out dst (meWrite tag k))'),
            'mdOut': (
                '(mdPut : SpMap -> SpConfig -> SpConfig) (mbWrite : Nat -> SpMap -> SpMap -> GvAsk -> SpMap)',
                'mdPut (pick SpMap pass (mbWrite r m (gaRam d) q) m) d'),
            'mdInput': (
                '(mdPut : SpMap -> SpConfig -> SpConfig) (maRead : Nat -> SpMap -> SpMap)',
                'mdPut (maRead r (gaRam c)) c'),
            'mdPack': (
                '(mdOut : Nat -> SpMap -> GvAsk -> Bit -> SpConfig -> SpConfig)',
                'spTickRec (fun (x : SpTick) => SpTick) spIdle '
                '(fun (b : Bit) (t : MeTag) (a : NList) (k : Nat) (d : SpConfig) => '
                'spEdge b t a k (mdOut r m q pass d))'),
        }
        for module, proof, owner, reject, sites in (
            ('Unique', 'mnDistinct', 'MnStore', None, (
                ('out d n))', 'out d (succ n)))'), ('maReal r m', 'maReal r u'),
                ('mnAfter r m d n x', 'mnAfter r m d n d'))),
            ('Final', 'mnStore', 'mbScatter', 'mbMiss', (
                ('upd prior', 'upd m'), ('add a i', 'add a zero'),
                ('(out j)', '(out a)'))),
            ('Step', 'mnPaid', 'mbWrite', None, (
                ('out dst', 'out src'), ('meWrite tag k', 'meWrite tag (succ k)'),
                ('(meWrite tag k)', 'k'))),
            ('Ram', 'mnByte', 'mdOut', None, (
                ('SpMap pass', 'SpMap yes'), ('q) m)', 'q) (gaRam d))'),
                ('mbWrite r m', 'mbWrite zero m'))),
            ('Issue', 'mnVirtual', 'mdInput', None, (
                ('maRead r', 'maRead zero'), ('maRead r (gaRam c)', 'gaRam c'))),
            ('Step', 'mnIssue', 'mdPack', None, (
                ('a k (mdOut', 'a (succ k) (mdOut'), ('q pass d', 'q yes d'),
                ('b t a k', 'b me_w a k'))),
            ('Final', 'mnStore', 'MbFinal', 'mbLast', (
                ('Lt i j', 'Lt j i'), ('Lt j k', 'Lt j i'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Motion' + module, proof, owner, *sites[0], factory=factories.get(owner),
                          more=sites[1:], reject=reject)

    def test_mapped_boot_mint(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('MintInterval', 'mtEvery', 'SrOutside', 'add a i', 'add a (succ i)', reject='liExtend')
        # Concrete mismatches unfold the physical map and image bounds past
        # checker fuel. Check each wire symbolically and its real specialization.
        # Keep the function result a single argument to Eq in the wire.
        wire = self.quay_factory
        self.quay_factory = lambda owner, line, *args: wire(
            owner, line.replace(' : GvAsk -> SpMap :=', ' : (GvAsk -> SpMap) :='), *args)
        permit = ('(gjBand : Nat -> Nat -> Nat -> Nat -> Bit) (gjRw asFloor : Nat)',
                  'fun (c : SpConfig) (w : Bit) (a n : Nat) => gjBand (pick Nat w gjRw zero) asFloor a n')
        for module, proof, owner, factory, sites in (
            ('Policy', 'mtPay', 'maPay', (
                '(abCheck : Ao -> Bit -> Nat -> Nat -> Bit) (gmQuery : Nat -> AvMem -> Ao) '
                '(andB orB : Bit -> Bit -> Bit) (maKernel : Bit -> Nat -> Nat -> Bit) '
                '(maTable : LoView -> SpMap -> AvMem) (lguardSpan : LoView -> Nat -> Nat -> Bit) '
                '(maPublic : LoView -> Nat -> SpMap -> LoView)',
                'andB (orB (maKernel w a n) (abCheck (gmQuery r (maTable v m)) w a n)) '
                '(lguardSpan (maPublic v r m) a n)'), (
                ('gmQuery r', 'gmQuery a'), ('m)) w a n', 'm)) no a n'))),
            ('Quiet', 'mtGate', 'mtPermit', permit, (
                ('Nat w', 'Nat no'),)),
            ('Permit', 'mtAllow', 'mtPermit', permit, (
                ('gjRw zero', 'zero gjRw'), ('asFloor a n', 'asFloor a (succ n)'))),
            ('Permit', 'mtReset', 'mtPermit', permit, (
                ('asFloor a', 'asFloor (succ a)'),)),
            ('Good', 'mtLowAll', 'MtView', (
                '(asFloor : Nat)', 'forall (p : Nat), Lt p asFloor -> Holds (v p)'), (
                ('Lt p asFloor', 'Lt p (succ asFloor)'), ('v p', 'v (succ p)'))),
            ('Quiet', 'mtAction', 'mtRef', (
                '(rzRun : SiImage -> SxPermit -> GxDevice -> GxInterrupt -> SpStep) (mtPermit : SxPermit)',
                'rzRun l mtPermit dev send'), (
                ('l mtPermit', 'l (fun (c : SpConfig) (w : Bit) (a n : Nat) => yes)'),)),
            ('Clear', 'mtClear', 'mtStatic', (
                '(gvInspect : SxCode -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
                '(siCode : SiImage -> SxCode)', 'gvInspect (siCode l) dev guOff send'), (
                ('siCode l', 'fun (pc : Nat) => siCode l (succ pc)'),)),
            ('Probe', 'mtPush', 'MtTo', (
                '(gvPass : SxPermit -> SpConfig -> GvAsk -> Bit) (maGate : LoView -> Nat -> SpMap -> SxPermit)',
                'Holds (gvPass (maGate v r m) x q)'), (
                ('v r m', 'v (succ r) m'), ('x q)', 'x gvSkip)'))),
            ('Miss', 'mtMiss', 'MnStore', (
                '(mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> SpMap) '
                '(maReal : Nat -> SpMap -> SpMap) (MnOnly : SpMap -> SpMap -> SpMap -> SpMap -> Nat -> Nat -> Prop) '
                '(mnAfter : Nat -> SpMap -> Nat -> Nat -> Nat -> SpMap)',
                'let loc := maReal r m; let out := mnAfter r m d n x; '
                'And (Eq SpMap u (mbScatter loc m out d n)) (MnOnly loc m u out d n)'), (
                ('out d n))', 'out n d))'), ('m d n x;', 'm d n d;'))),
            ('Upper', 'mtEnd', 'MtFit', (
                '(gvPass : SxPermit -> SpConfig -> GvAsk -> Bit) (mtPermit : SxPermit)',
                'Holds (gvPass mtPermit c q)'), (
                ('c q)', 'c gvSkip)'),)),
            ('Effect', 'mtEffect', 'mbWrite', (
                '(mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> SpMap) '
                '(maReal : Nat -> SpMap -> SpMap) (meWrite meRead : MeTag -> Nat -> Nat)',
                'gvRec (fun (q : GvAsk) => SpMap) m (fun (tag : MeTag) (src dst k : Nat) => '
                'mbScatter (maReal r m) m out dst (meWrite tag k))'), (
                ('out dst', 'out src'), ('meWrite tag k', 'meRead tag k'),
                ('m out dst', 'm m dst'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Mint' + module, proof, owner, *sites[0], factory=factory, more=sites[1:])

    def test_mapped_boot_muse(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct mismatches unfold the dispatcher past the checker budget.
        # Check the real closure before and after specializing each wire.
        factories = {
            'muStep': (
                '(mdRun : DdFetch -> SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep)',
                'mdRun d p root dev (gxPublic Bit muOff) send'),
            'MuOne': (
                '(gePC : Nat) (mtLow : LoView) (And : Prop -> Prop -> Prop) (LoCfg : LoView -> SpConfig -> SpConfig -> Prop) (GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
                '(LoTick : LoView -> SpTick -> SpTick -> Prop) (Holds : Bit -> Prop)',
                'forall (c e : SpConfig), LoCfg mtLow c e -> GdLoaded gePC l c -> Holds (test e) -> '
                'And (Holds (ask c)) (LoTick mtLow (s c) (t e))'),
            'miRaw': (
                '(gvLinked : Nat -> SiImage -> SxPermit -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep) '
                '(gePC : Nat) (maGate : LoView -> Nat -> SpMap -> SxPermit)',
                'gvLinked gePC l (maGate v r m) dev (gxPublic Bit en) send'),
            'rzRun': (
                '(gePC : Nat) (guOff : SpConfig -> Bit) '
                '(siMachine : Nat -> SiImage -> SxPermit -> SpEval -> (SpConfig -> Bit) -> SpEnv -> SpStep)',
                'siMachine gePC l p (gxRaw p dev) guOff (gxEnv p send)'),
            'mdAsk': (
                '(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
                '(mdInput : Nat -> SpConfig -> SpConfig) (gePC : Nat)',
                'fun (c : SpConfig) => vsProbe d gePC dev irq send (mdInput (gxPublic Nat root c) c)'),
            'maGate': (
                '(maPay : LoView -> Nat -> SpMap -> Bit -> Nat -> Nat -> Bit)',
                'fun (c : SpConfig) => maPay v r m'),
            'mdInput': (
                '(mdPut : SpMap -> SpConfig -> SpConfig) (maRead : Nat -> SpMap -> SpMap)',
                'mdPut (maRead r (gaRam c)) c'),
            'mdOut': (
                '(mdPut : SpMap -> SpConfig -> SpConfig) (mbWrite : Nat -> SpMap -> SpMap -> GvAsk -> SpMap)',
                'mdPut (pick SpMap pass (mbWrite r m (gaRam d) q) m) d'),
        }
        for module, proof, owner, sites in (
            ('Step', 'muOne', 'muStep', (
                ('p root dev', 'p (fun (pc : Nat) (a : NList) (r w : SpMap) => zero) dev'),
                ('gxPublic Bit muOff', 'fun (c : SpConfig) => yes'))),
            ('Step', 'muOne', 'MuOne', (
                ('GdLoaded gePC l c', 'GdLoaded gePC l e'), ('mtLow c e', 'mtLow e c'),
                ('ask c', 'ask e'), ('test e', 'test c'))),
            ('Run', 'muRun', 'MuOne', (
                ('s c', 's e'), ('(t e)', '(s e)'))),
            ('After', 'muClean', 'gaBad', (('=> bad', '=> stop'),)),
            ('Link', 'muLink', 'miRaw', (
                ('maGate v r m', 'maGate v zero m'), ('gvLinked gePC', 'gvLinked zero'))),
            ('Link', 'muLink', 'rzRun', (('guOff', '(fun (c : SpConfig) => yes)'),)),
            ('Probe', 'muProbe', 'mdAsk', (
                ('mdInput (gxPublic Nat root c) c', 'c'), ('d gePC', 'd zero'),
                ('gxPublic Nat root c', 'zero'))),
            ('Safe', 'muSafe', 'maGate', (
                ('maPay v r m', 'maPay v zero m'), ('maPay v r m', 'maPay v (succ r) m'))),
            ('Tick', 'muTick', 'mdInput', (
                ('maRead r', 'maRead zero'), ('maRead r (gaRam c)', 'gaRam c'))),
            ('Pack', 'muPack', 'mdOut', (
                ('SpMap pass', 'SpMap yes'), ('mbWrite r m', 'mbWrite zero m'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Muse' + module, proof, owner, *sites[0],
                          factory=factories.get(owner), more=sites[1:])

    def test_mapped_boot_mast_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct conversion of mismatched machine states exhausts the checker.
        # Check both the original closure and the specialized symbolic wiring.
        factories = {
            'MsArgs': (
                '(And : Prop -> Prop -> Prop) (srLoad : SpMap -> Nat -> Nat -> Nat) (alLit : W64 -> Nat) (eeLow'
                ' : Nat -> Nat) (two four : Nat)',
                'And (Eq Nat (srLoad x (alLit 0x1cbff8) eight) (alLit 0x10020b)) (Eq Nat (srLoad x (alLit '
                '0x1cbfe8) eight) (eeLow (w two)))'),
            'erGate': (
                '(srStore : SpMap -> Nat -> Nat -> Nat -> SpMap) (add swRight : Nat -> Nat -> Nat) (two four '
                'six ib10 erWord : Nat)',
                'srStore (srStore (srStore m a two v) (add a two) four erWord) (add a six) two (swRight v ib10)'),
            'mtLow': (
                '(avTest : Nat -> Nat -> Bit) (asFloor : Nat)',
                'fun (p : Nat) => avTest p asFloor'),
            'wkRam': (
                '(wkSaved : SpMap -> SpMap -> SpMap) (ehPushed rxTables : SpMap -> SpMap)',
                'wkSaved u (ehPushed (rxTables m))'),
            'GvGood': (
                '(And : Prop -> Prop -> Prop) (GvEqual : SpStep -> SpStep -> SpConfig -> Nat -> Prop) (GvClear '
                ': SpStep -> (SpConfig -> Bit) -> SpConfig -> Nat -> Prop)',
                'And (GvEqual s t c n) (GvClear s test c n)'),
            'gvTest': (
                '(gvPass : SxPermit -> SpConfig -> GvAsk -> Bit) (gvAll : SxPermit)',
                'gvPass p c (probe c)'),
            'mdGate': (
                '(maPay : LoView -> Nat -> SpMap -> Bit -> Nat -> Nat -> Bit) (gaRam : SpConfig -> SpMap)',
                'fun (c : SpConfig) => maPay v (gxPublic Nat root c) (gaRam c)'),
            'eeReset': (
                '(rzDevice eeDevice : GxDevice -> GxDevice)',
                'rzDevice (eeDevice other)'),
        }
        for module, proof, owner, sites in (
            ('Root', 'msrSlot', 'msRoot', (
                ('w four', 'r four'), ('w four', 'w two'))),
            ('Words', 'msArgs', 'MsArgs', (
                ('0x1cbff8', '0x1cbff0'), ('0x10020b', '0x10020c'),
                ('0x1cbfe8', '0x1cbff0'), ('w two', 'w four'),
                ('0x1cbff8', '0x1caff8'), ('0x1cbfe8', '0x1cafe8'))),
            ('Gates', 'msGates', 'erGate', (
                ('m a two v', 'm a two a'), ('add a six', 'add a four'))),
            ('Cell', 'msTables', 'mtLow', (
                ('avTest p asFloor', 'avTest asFloor p'), ('avTest p asFloor', 'avTest p (succ asFloor)'))),
            ('Seen', 'msSeen', 'wkRam', (
                ('rxTables m', 'rxTables u'), ('wkSaved u', 'wkSaved m'))),
            ('Link', 'msLink', 'GvGood', (
                ('GvEqual s t', 'GvEqual s s'), ('GvClear s', 'GvClear t'))),
            ('Clear', 'msGood', 'gvTest', (
                ('gvPass p', 'gvPass gvAll'),)),
            ('Lift', 'msLift', 'mdGate', (
                ('gxPublic Nat root c', 'zero'),)),
            ('Land', 'msLand', 'eeReset', (
                ('eeDevice other', 'other'), ('rzDevice (eeDevice other)', 'eeDevice other'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Mast' + module, proof, owner, *sites[0], factory=factories.get(owner), more=sites[1:])

    def test_switch_optimum_controls(self):
        # Keep the induction variables symbolic. Check the actual store fold
        # separately from the rank argument and the transfer between inputs.
        # SpMap is Nat -> Nat. Parenthesize the arrow for the generic Eq witness.
        factory = self.quay_factory

        def wire(owner, line, params, expected):
            if owner == 'nnRank':
                line = line.replace(' : Nat -> Nat :=', ' : (Nat -> Nat) :=')
            return factory(owner, line, params, expected)

        self.quay_factory = wire
        self.addCleanup(delattr, self, 'quay_factory')
        factories = {
            'nnCold': ('(nnSelect : LoView -> SpMap -> SpMap -> SpMap) (nnFlip : Nat -> Nat)',
                       'nnSelect v (fun (p : Nat) => nnFlip (f p)) f'),
            'nnRank': ('(nbTake : LoView -> Nat -> Bit) (beq : Nat -> Nat -> Bit)',
                       'natRec (fun (n : Nat) => Nat) zero (fun (p r : Nat) => '
                       'pick Nat (andB (nbTake v p) (beq (m p) (f p))) (succ r) r)'),
            'nnCost': ('(nnPlan : LoView -> Nat -> NList) (siLength : NList -> Nat)',
                       'siLength (nnPlan v n)'),
            'NnFlat': ('(NbRAM : SpMap -> SpMap -> Prop) (siLength : NList -> Nat)',
                       'forall (m u : SpMap), NbRAM f m -> NbRAM f u -> '
                       'Eq Nat (siLength (schedule m)) (siLength (schedule u))'),
            'NnCorrect': ('(nnReplay : NnOp -> SpMap -> NList -> SpMap) '
                          '(NnDone : LoView -> SpMap -> SpMap -> Nat -> Prop)',
                          'forall (m : SpMap), NbRAM f m -> NnDone v f (nnReplay op m (schedule m)) n'),
        }
        for module, proof, owner, sites in (
            ('Cold', 'nncFlip', 'nnFlip', (
                ('one zero', 'zero zero'), ('one zero', 'one one'))),
            ('Legal', 'nnLegal', 'nnCold', (
                ('nnFlip (f p)', 'f p'), ('nnFlip (f p)', 'nnFlip (f (succ p))'))),
            ('Zero', 'nnEmpty', 'nnRank', (
                ('(f p)', '(m p)'), ('(succ r) r', '(succ r) (succ r)'))),
            ('Done', 'nnDone', 'nnCost', (
                ('nnPlan v n', 'nnPlan v (succ n)'),)),
            ('Rank', 'nnSame', 'nnRank', (
                ('(m p)', '(m (succ p))'), ('(f p)', '(f r)'))),
            ('Gain', 'nnGain', 'nnPlus', (
                ('(succ r) r', 'r (succ r)'), ('(succ r) r', '(succ (succ r)) r'))),
            ('Gain', 'nnGain', 'nnRank', (
                ('(nbTake v p)', '(nbTake v r)'), ('(succ r) r', '(succ r) zero'))),
            ('Replay', 'nnpWrite', 'nnReplay', (
                ('upd u p', 'upd m p'), ('upd u p', 'upd u (succ p)'),
                ('(siLength xs) u p', '(siLength xs) m p'), ('siLength xs', 'p'))),
            ('Replay', 'nnReplayCost', 'nnReplay', (
                ('(siLength xs) u p', '(siLength xs) u (succ p)'), ('upd u p', 'upd u (siLength xs)'))),
            ('Floor', 'nnMinimum', 'NnFlat', (
                ('(schedule u)', '(schedule m)'),)),
            ('Floor', 'nnMinimum', 'NnCorrect', (
                ('nnReplay op m', 'nnReplay op f'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Needle' + module, proof, owner, *sites[0], more=sites[1:],
                          factory=factories.get(owner),
                          reject={'nnPlus': 'nnOld', 'nnReplay': 'nnpWrite'}.get(owner))

    def test_switch_blend(self):
        # Group the function type for quay_factory's Eq argument.
        base = self.work / 'NestBase.form'
        signature = 'nnPlan (v : LoView) : Nat -> NList'
        self.assertEqual(base.read_text().count(signature), 1)
        base.write_text(base.read_text().replace(signature, 'nnPlan (v : LoView) : (Nat -> NList)'))
        wires = {
            'nnPlan': ('(nbTake : LoView -> Nat -> Bit)',
                       'natRec (fun (n : Nat) => NList) nil '
                       '(fun (n : Nat) (xs : NList) => pick NList (nbTake v n) (cons n xs) xs)'),
            'nnMove': ('(nnReplay : NnOp -> SpMap -> NList -> SpMap) (nnRead : SpMap -> NnOp) '
                       '(nnPlan : LoView -> Nat -> NList)', 'nnReplay (nnRead fresh) stale (nnPlan v n)'),
            'nnSelect': ('(nbTake : LoView -> Nat -> Bit)',
                         'fun (p : Nat) => pick Nat (nbTake v p) (fresh p) (stale p)'),
            'nbTake': ('(gjRw gjPages : Nat) (leb avTest : Nat -> Nat -> Bit)',
                       'andB (v p) (andB (leb gjRw p) (avTest p gjPages))'),
        }
        for module, proof, owner, reject, sites in (
            ('At', 'nnaStep', 'nnPlan', None, (
                ('cons n xs', 'cons n (cons n xs)'),
                ('cons n xs', 'cons (succ n) xs'),
                ('nbTake v n', 'nbTake v (succ n)'),
                ('(cons n xs) xs', 'xs (cons n xs)'))),
            ('At', 'nnAt', 'nnReplay', 'nnbStep', (
                ('upd u p', 'upd u (succ p)'),
                ('u p))', 'u (succ p)))'),
                ('upd u p', 'upd m p'))),
            ('At', 'nnAt', 'nnRead', 'nnbStep', (
                ('=> fresh', '=> u'),)),
            ('Above', 'nnAbove', 'nnMove', None, (
                ('nnRead fresh', 'nnRead stale'),
                ('stale (nnPlan', 'fresh (nnPlan'),
                ('nnPlan v n', 'nnPlan v (succ n)'))),
            ('At', 'nnAt', 'nnSelect', None, (
                ('fresh p', 'stale p'), ('stale p', 'fresh p'),
                ('fresh p', 'fresh (succ p)'))),
            ('All', 'nbHidden', 'nbTake', None, (
                ('v p', 'v (succ p)'), ('v p', 'yes'))),
            ('All', 'nbFixed', 'nbTake', None, (
                ('leb gjRw p', 'leb p gjRw'),
                ('avTest p gjPages', 'leb p gjPages'))),
            ('All', 'nbView', 'NbBase', 'nbvFixed', (
                ('a p', 'm p'), ('m p', 'm (succ p)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Needle' + module, proof, owner, *sites[0], factory=wires.get(owner),
                          more=sites[1:], reject=reject)

    def test_switch_save_controls(self):
        # Keep the full switch proofs, but abstract the page-sized copy when
        # comparing the direction of its two input maps.
        blend = '(nbBlend : LoView -> SpMap -> SpMap -> SpMap)'
        for module, proof, owner, wire, sites in (
            ('Switch', 'nbSwitch', 'nbOpen', (blend, 'mdPut (nbBlend v (gaRam c) m) c'), (
                ('(gaRam c) m', 'm (gaRam c)'), ('(gaRam c) m', 'm m'),
                ('(gaRam c) m', '(gaRam c) (gaRam c)'))),
            ('Switch', 'nbLow', 'nbOpen', (blend, 'mdPut (nbBlend v (gaRam c) m) c'), (
                ('nbBlend v (gaRam c) m', 'm'),)),
            ('Switch', 'nbFirst', 'NbWhole',
             ('(NbRAM : SpMap -> SpMap -> Prop) (NbSaved : SpMap -> SpConfig -> Prop)',
              'And (NbRAM a m) (forall (j : Nat), NbSaved a (b j))'), (
                ('b j', 'b zero'), ('NbRAM a m', 'NbRAM a a'))),
            ('Move', 'nsUpdate', 'nbClose', (blend, 'mdPut (nbBlend v (gaRam d) (gaRam c)) d'), (
                ('(gaRam d) (gaRam c)', '(gaRam c) (gaRam d)'),
                ('gaRam d', 'gaRam c'), ('gaRam c', 'gaRam d'), ('c)) d', 'c)) c'))),
            ('Move', 'nsKeep', 'nsSave',
             ('(nbClose : LoView -> SpConfig -> SpConfig -> SpConfig)', 'nbFile b i (nbClose (v i) (b i) d)'), (
                ('v i', 'v zero'), ('b i) d', 'b zero) d'), ('(b i) d', 'd (b i)'),
                ('(b i) d', '(b i) (b i)'))),
            ('Move', 'nsElse', 'nsSave',
             ('(nbFile : NbFiles -> Nat -> SpConfig -> NbFiles) (nbClose : LoView -> SpConfig -> SpConfig -> SpConfig)',
              'nbFile b i (nbClose (v i) (b i) d)'), (
                ('nbFile b i', 'nbFile b zero'),)),
            ('Index', 'nbSkip', 'nbFile', None, (
                ('b j', 'b i'), ('b j', 'b zero'), ('c (b j)', '(b j) c'))),
            ('Index', 'nbThere', 'nbFile', None, (
                ('beq i j', 'beq zero j'), ('c (b j)', '(b i) (b j)'))),
            ('Move', 'nsAfter', 'NbSaved',
             ('(NbRAM : SpMap -> SpMap -> Prop) (gaRam : SpConfig -> SpMap)',
              'NbRAM a (gaRam c)'), (('a (gaRam c)', 'a a'),)),
            ('Post', 'nsBoth', 'nsPost', None, (('=> d)', '=> c)'),)),
        ):
            with self.subTest(proof=proof):
                self.pair('Nest' + module, proof, owner, *sites[0], factory=wire, more=sites[1:])

    def test_switch_output_follow(self):
        # Comparing expanded MkStable states exhausts fuel. Check the edge
        # selector before its consumer, retaining the full nsFollow closure.
        class PostControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                line = line.replace(' : SpTick -> SpConfig :=', ' : (SpTick -> SpConfig) :=')
                return super().quay_factory(owner, line, params, expected)

        control = PostControl()
        control.work, control.cut = self.work, self.cut
        control.pair('NestPost', 'nsFollow', 'nsPost', '=> d)', '=> c)', factory=(
            '', 'spTickRec (fun (t : SpTick) => SpConfig) c '
            '(fun (q : Bit) (op : MeTag) (a : NList) (k : Nat) (d : SpConfig) => d)'))

    def test_switch_output_controls(self):
        for module, proof, owner, sites in (
            ('Post', 'nsBoth', 'nsPost', (('=> d)', '=> bitRec (fun (b : Bit) => SpConfig) d c q)'),)),
            ('Watch', 'nsHere', 'nsSee', (
                ('(nsRecord x t h)', 'h'), ('x t h)', 'x spIdle h)'))),
            ('Watch', 'nsAway', 'nsSee', (
                ('beq i j', 'beq i i'), ('t h) h', 't h) (spEnd x)'))),
            ('Count', 'nsMiss', 'nsCount', (
                ('(beq i j)', 'yes'), ('(succ n) n', '(succ n) zero'),
                ('(succ n) n', '(succ n) (succ n)'))),
            ('Count', 'nsInc', 'nsCount', (('(succ n)', 'n'),)),
            ('Emit', 'nsEmit', 'nsRecord', (
                ('SpHistory) h', 'SpHistory) (spEnd x)'),
                ('k h) t', 'k (spEnd d)) t'), ('spMore x', 'spMore d'))),
            ('Solo', 'nsSolo', 'nsRecord', (
                ('x q op', 'x no op'), ('q op a', 'q me_r a'),
                ('op a k', 'op nil k'), ('a k h', 'a (succ k) h'),
                ('a k h', 'a zero h'))),
            ('Focus', 'nsFocus', 'nsOnly', (
                ('cons j q', 'cons n q'), ('cons j q', 'cons j nil'),
                ('NList) nil', 'NList) (cons j nil)'))),
            ('Limit', 'nsLimit', 'nsCount', (
                ('Nat) zero', 'Nat) (succ zero)'), ('(succ n)', '(succ (succ n))'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Nest' + module, proof, owner, *sites[0], more=sites[1:])

    def test_switch_invariant(self):
        # Expanded physical states exhaust fuel on mismatch. Specialize the
        # symbolic selectors back to their real bodies in each full closure.
        class EventControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                if owner == 'nsEnd':
                    line = line.replace('NsLast SpHistory', '(SpMap -> NbFiles -> SpHistory)')
                    return super().quay_factory(owner, line, params, expected)
                line = line.replace('NsEvent Prop', '(Nat -> SpConfig -> SpTick -> Prop -> Prop)')
                line = line.replace('NbSteps', 'Nat -> SpConfig -> SpTick')
                line = line.replace('NbViews', 'Nat -> LoView')
                line = line.replace('NcCheck', 'Nat -> SpConfig -> SpTick -> Prop')
                params = '(SiImage LoView SpMap SpConfig SpTick : Type) (gePC : Nat) (spIdle : SpTick) ' + params
                return super().quay_factory(owner, line, params, expected)

        control = EventControl()
        control.work, control.cut = self.work, self.cut
        control.pair('NookAll', 'ncAll', 'ncAt', 'gePC l x', 'gePC l y', factory=(
            '(nsPost : SpConfig -> SpTick -> SpConfig) (GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
            '(NbSaved : SpMap -> SpConfig -> Prop) (MkStable : LoView -> SpConfig -> SpConfig -> Prop) '
            '(And : Prop -> Prop -> Prop)',
            'fun (j : Nat) (x : SpConfig) (t : SpTick) (rest : Prop) => let y := nsPost x t; '
            'And (Eq SpTick t (s j x)) (And (GdLoaded gePC l x) (And (NbSaved a x) '
            '(And (MkStable (v j) x y) (And (GdLoaded gePC l y) (And (NbSaved a y) '
            '(And (check j x t) rest))))))'), more=(
                ('s j x', 's j y'), ('NbSaved a x', 'NbSaved a y'), ('(v j) x y', '(v j) y x'),
                ('gePC l y', 'gePC l x'), ('NbSaved a y', 'NbSaved a x'),
                ('check j x t', 'check j y t'), ('check j x t', 'check j x spIdle'),
                ('check j x t', 'check (succ j) x t'))),
        control.pair('NookProof', 'ncProof', 'nsEnd', '(b j)', '(b (succ j))', factory=(
            '(nbOpen : LoView -> SpMap -> SpConfig -> SpConfig) (spEnd : SpConfig -> SpHistory)',
            'fun (m : SpMap) (b : NbFiles) => spEnd (nbOpen (v j) m (b j))'),
            more=(('(v j)', '(v (succ j))'), ('m (b j)', '(gaRam (b j)) (b j)')))
        for module, proof, sites in (
            ('Carry', 'ncCarry', (('nbClose (v i) (b i) d', 'nbClose (v i) d (b i)'),
                                  ('(b i)', '(b (succ i))'))),
            ('Other', 'ncElse', (('nbFile b i', 'nbFile b (succ i)'), ('(v i)', '(v (succ i))'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Nook' + module, proof, 'nsSave', *sites[0], more=sites[1:], factory=(
                    '(nbFile : NbFiles -> Nat -> SpConfig -> NbFiles) '
                    '(nbClose : LoView -> SpConfig -> SpConfig -> SpConfig)',
                    'nbFile b i (nbClose (v i) (b i) d)'))
        for module, proof, owner, reject, sites in (
            ('Emit', 'ncHead', 'theorem ncHead', 'ncHead', (
                ('a := nsRecord x', 'a := nsRecord e'), ('b := nsSee j j', 'b := nsSee j (succ j)'))),
            ('Owner', 'ncOwner', 'theorem ncOwner', 'ncOwner', (
                ('r := nsOnly j n', 'r := nsOnly j (succ n)'),)),
            ('Proof', 'ncProof', 'theorem ncProof', 'ncProof', (
                ('world j i q', 'world i j q'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Nook' + module, proof, owner, *sites[0], more=sites[1:], reject=reject)

    def test_switch_prices(self):
        # Keep the real specialization in each proof. Check the wiring at
        # symbolic costs and observers before unfolding the full scheduler.
        cost = 'nnCost v gjPages'
        pad = ('(gjPages : Nat) (add : Nat -> Nat -> Nat) (nnCost : LoView -> Nat -> Nat)', f'add ({cost}) ({cost})')
        fee = '(nrPads : NbViews -> SpMap) (nrFee : NbViews -> NbSteps -> SpMap -> NrRate -> Nat -> NList -> SpMap -> NbFiles -> Nat)'
        factories = {
            'nrPad': pad,
            'NrPaid': (fee + ' (nsCount : Nat -> NList -> Nat) (spTotal : NrRate -> SpHistory -> Nat) (nrTotal : Nat -> Nat -> Nat -> Nat) (nrPad : LoView -> Nat)',
                       'forall (f : NrRate), Eq Nat (nrFee v s (nrPads v) f j q m b) '
                       '(nrTotal (nrPad (v j)) (nsCount j q) (spTotal f h))'),
            'NrMatch': (fee + ' (nsView : NbViews -> NbSteps -> Nat -> NList -> SpMap -> NbFiles -> SpHistory) '
                        '(NrSeen : LoView -> SpHistory -> SpHistory -> Prop)',
                        'And (NrSeen (v j) (nsView v s j x m b) (nsView v s j y u c)) '
                        '(forall (f : NrRate), Eq Nat (nrFee v s (nrPads v) f j x m b) (nrFee v s (nrPads v) f j y u c))'),
            'NrOne': ('(LoVisible : LoView -> SpHistory -> SpHistory -> Prop) '
                      '(nsView : NbViews -> NbSteps -> Nat -> NList -> SpMap -> NbFiles -> SpHistory) '
                      '(NrPaid : NbViews -> NbSteps -> Nat -> NList -> SpMap -> NbFiles -> SpHistory -> Prop)',
                      'let n := nsCount j q; let u := nsOnly j n; let h := spRun (s j) n e; '
                      'And (LoVisible (v j) (nsView v s j q m b) h) '
                      '(And (LoVisible (v j) (nsView v s j u m b) h) (NrPaid v s j q m b h))'),
        }
        for module, proof, owner, sites in (
            ('Slots', 'nrPlus', 'nrItem', (
                ('add r (nrEdge f t)', 'add r r'),
                ('add r (nrEdge f t)', 'add zero (nrEdge f t)'),
                ('(p i)', 'zero'))),
            ('Slots', 'nrLess', 'nrItem', (
                ('beq i j', 'beq i i'), ('(p i)) r', '(p i)) (add r (p i))'))),
            ('Tag', 'nrTag', 'nrEdge', (
                ('Nat) zero', 'Nat) (succ zero)'), ('f op k', 'f op zero'))),
            ('Charge', 'nrCost', 'nrTotal', (
                ('mul p n', 'mul p p'), ('add k', 'add n'))),
            ('Pad', 'nrPadBound', 'nrPad', (('add k k', 'add k (succ k)'),)),
            ('Pad', 'nrGrow', 'nrPad', (('add k k', 'k'),)),
            ('Seen', 'nrSeen', 'NrEnd', (('end d', 'end c'),)),
            ('Seen', 'nrSeen', 'NrJoin', (
                ('join d', 'join c'), ('join d b t a k', 'join d b t a zero'))),
            ('Seen', 'nrSeen', 'NrSeen', (('join y', 'join x'),)),
            ('Isolation', 'nrPay', 'NrPaid', (
                ('nsCount j q', 'nsCount zero q'), ('nrPad (v j)', 'nrPad (v zero)'))),
            ('Isolation', 'nrMatch', 'NrMatch', (
                ('nsView v s j y u c', 'nsView v s j y m c'), ('f j y u c', 'f j y u b'))),
            ('Isolation', 'nrIso', 'NrOne', (
                ('j u m b', 'zero u m b'), ('j q m b h', 'j u m b h'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Noria' + module, proof, owner, *sites[0], factory=factories.get(owner), more=sites[1:])

    def test_switch_clear(self):
        for module, proof, owner, sites in (
            ('Law', 'nvCheck', 'NvCases', (
                ('s j', 's zero'), ('g j', 'g zero'), ('b j', 'b zero'),
                ('nsCount j q', 'nsCount zero q'))),
            ('Rest', 'nvRest', 'GvClear', (
                ('Lt i n', 'Lt n i'), ('gvAfter s c i', 'gvAfter s c n'))),
            ('Compare', 'nvStep', 'GvAt', (
                ('paid free)', 'paid paid)'), ('paid free)', 'free paid)'),
                ('Same test no', 'Same test yes'), ('Stopped c paid', 'Stopped c free'))),
            ('Compare', 'nvBad', 'GvStopped', (('GvAbort c d', 'GvAbort d c'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Nave' + module, proof, owner, *sites[0], more=sites[1:])

        # Direct mismatches under schedule induction exhaust the checker.
        # Keep the schedule fold and comparisons symbolic at the wiring boundary.
        for module, proof, owner, params, expected, sites in (
            ('Law', 'nvOne', 'NvOne',
             '(NvSlot : NbViews -> NbSteps -> NvPay -> Nat -> NList -> SpMap -> NbFiles -> Prop) '
             '(GvClear : SpStep -> (SpConfig -> Bit) -> SpConfig -> Nat -> Prop) (nsCount : Nat -> NList -> Nat)',
             'forall (m : SpMap) (b : NbFiles) (e : SpConfig), NsInit v j a m b e -> '
             'NvIff (NvSlot v s g j q m b) (GvClear (s j) (g j) e (nsCount j q))',
             (('g j q', 'g zero q'), ('nsCount j q', 'nsCount zero q'),
              ('s j)', 's zero)'), ('g j)', 'g zero)'), ('e (nsCount', '(b j) (nsCount'))),
            ('Erase', 'nvFree', 'NvRule',
             '(GvAt : SpConfig -> Bit -> SpTick -> SpTick -> Prop)',
             'forall (j : Nat) (x : SpConfig), GvAt x (g j x) (s j x) (t j x)',
             (('s j x', 't j x'), ('t j x', 's j x'), ('g j x', 'g zero x'))),
            ('Erase', 'nvFree', 'NvErase',
             '(nsGo : forall (u: NbViews) (w: NbSteps) (D: Type), NsLast D -> NsEvent D -> NList -> NsLast D)',
             'forall (A : Type) (end : NsLast A) (event : NsEvent A), '
             'Eq A (nsGo v s A end event q m b) (nsGo v t A end event q m b)',
             (('v t A', 'v s A'), ('v s A', 'v t A'), ('v t A end event q', 'v t A end event nil'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Nave' + module, proof, owner, *sites[0], more=sites[1:],
                          factory=(params, expected))

    def test_switch_refusal_controls(self):
        for module, proof, owner, reject, sites in (
            ('Beyond', 'njbProbe', 'njProbe', 'njbProbe', (
                ('g i x', 'g (succ i) x'), ('(succ r) zero', 'zero (succ r)'),
                ('(succ r)', 'r'), ('r) zero', 'r) r'))),
            ('Length', 'njLen', 'njPart', 'njLen', (
                ('cons i (r n)', 'r n'), ('cons i (r n)', 'cons i nil'))),
            ('Sticky', 'njSticky', 'njJoin', 'njsInd', (
                ('cons i out', 'cons i t'), ('cons i out', 'cons (succ i) out'),
                ('=> NList) r', '=> NList) nil'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Nudge' + module, proof, owner, *sites[0], more=sites[1:], reject=reject)

        # Concrete mismatches unfold the entire shared execution. Keep its
        # operands symbolic, specializing back into the complete law closure.
        logic = '(And : Prop -> Prop -> Prop) (NvCases : NbSteps -> NvPay -> NList -> NbFiles -> Prop) '
        scan = '(njScan : NbViews -> NbSteps -> NvPay -> NList -> NsLast Nat) '
        part = '(njPart : NList -> Nat -> NList) '
        before = '(njBefore : NbViews -> NbSteps -> NList -> Nat -> forall (A: Type), NsLast A -> NsLast A) '
        for owner, params, expected, sites in (
            ('NjStop', logic + scan + part + before + '(njId : NList -> Nat -> Nat) (njJoin : NList -> NList -> NList) '
             '(NjBlocked : NbViews -> NbSteps -> NvPay -> Nat -> NsLast Prop)',
             'let j := njId q k; And (njBefore v s q k Prop (NjBlocked v s g j) m b) '
             '(And (njBefore v t q k Prop (NjBlocked v s g j) m b) '
             '(And (forall (n : Nat), Lt k n -> Le n (siLength q) -> NvCases s g (njPart q n) b -> Falsity) '
             '(forall (r : NList), Eq Nat (njScan v s g (njJoin q r) m b) k)))', (
                 ('njId q k', 'njId q (succ k)'), ('njJoin q r', 'njJoin r q'),
                 ('v t q k', 'v t q (succ k)'), ('v s q k', 'v t q k'),
                 ('njScan v s', 'njScan v t'), ('njPart q n', 'njPart q k'))),
            ('NjPass', logic + part + before + '(NbWhole : SpMap -> NsLast Prop) (siLength : NList -> Nat) '
             '(NvAll : NbViews -> NbSteps -> NvPay -> NList -> NsLast Prop) '
             '(NvErase : NbViews -> NbSteps -> NbSteps -> NList -> NsLast Prop)',
             'let p := njPart q n; And (Eq Nat (siLength p) n) (And (NvAll v s g p m b) '
             '(And (NvCases s g p b) (And (NvErase v s t p m b) (njBefore v t q n Prop (NbWhole a) m b))))', (
                 ('njPart q n', 'njPart q (succ n)'), ('g p m b', 'g q m b'),
                 ('v s t p', 'v t s p'), ('v t q n', 'v s q n'), ('NbWhole a', 'NbWhole m'))),
            ('NjFirst', logic + scan + '(siLength : NList -> Nat) (NvIff : Prop -> Prop -> Prop) '
             '(NjPass : NbViews -> NbSteps -> NbSteps -> NvPay -> SpMap -> NList -> SpMap -> NbFiles -> Nat -> Prop) '
             '(NjStop : NbViews -> NbSteps -> NbSteps -> NvPay -> NList -> SpMap -> NbFiles -> Nat -> Prop)',
             'let k := njScan v s g q m b; let n := siLength q; '
             'And (Le k n) (And (Eq Nat k (njScan v t g q m b)) '
             '(And (NvIff (Eq Nat k n) (NvCases s g q b)) '
             '(And (forall (i : Nat), Le i k -> NjPass v s t g a q m b i) '
             '(Lt k n -> NjStop v s t g q m b k))))', (
                 ('v s g q m b;', 'v t g q m b;'), ('v t g q m b)', 'v s g q m b)'),
                 ('Le i k', 'Le i n'), ('Lt k n', 'Lt n k'))),
        ):
            with self.subTest(owner=owner):
                self.pair('NudgeLaw', 'njLaw', owner, *sites[0], (params, expected), more=sites[1:])

    def test_switch_issuer_controls(self):
        # Direct mismatches unfold the dispatcher past the checker budget.
        # Factor just the selected operand before cutting, as in keystone timing.
        # The real consumer must still check with the identity wire in place.
        for module, proof, owner, contexts in (
            ('Rule', 'ndRule', 'ndStep', ('mdGate (v @)', '(dev @)')),
            ('Rule', 'ndRule', 'theorem ndRule', ('(send @)', '(en @)')),
            ('Public', 'ndPublic', 'ndAsk', ('(r @)', '(dev @)')),
            ('Public', 'ndPublic', 'ndTest', ('(v @)', 'en send @)')),
            ('Public', 'ndPublic', 'theorem ndPublic', ('(dev @)', '(send @)')),
            ('Each', 'ndEach', 'ndCheck', ('(a @)', '(bill @ x)')),
            ('Exact', 'ndTape', 'ndBook', ('(en @)', '(send @)')),
            ('Exact', 'ndTape', 'theorem ndTape', ('(dev @)', '(send @)')),
            ('Same', 'ndMatch', 'theorem ndMatch', ('meter @ x', 'nbFirst v a m b h @')),
            ('Law', 'ndSystem', 'theorem ndSystem', ('ndBoth v @ t', 'ndMatch l v @ bill')),
            ('Law', 'ndPhysical', 'theorem ndPhysical', ('ndSystem l v @ t', 'ndCheck d i v r @ bill')),
        ):
            path = self.work / ('Node' + (module if owner.startswith('theorem ') else 'Base') + '.form')
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            if module == 'Law':
                params, kind, args, arg, wrong = '(s bill : NbSteps)', 'NbSteps', 's bill', 's', 'bill'
            else:
                arg = 'i' if module == 'Same' else 'j'
                params, kind, args, wrong = f'({arg} : Nat)', 'Nat', arg, 'zero'
            for context in contexts:
                with self.subTest(owner=owner, context=context):
                    site = context.replace('@', arg)
                    self.assertEqual(decl.count(site), 1, decl)
                    helper = f'def ndcArg {params} : {kind} := {arg}\n\n'
                    wired = decl.replace(site, context.replace('@', f'(ndcArg {args})'))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair('Node' + module, proof, 'ndcArg', ':= ' + arg,
                                  ':= ' + wrong, factory=('', arg))
                    finally:
                        path.write_text(source)

    def test_switch_tickets(self):
        (self.work / 'ElfPayload.form').touch()
        # Concrete stack and RAM mismatches exhaust the checker. Abstract
        # only the constructors, then specialize back into ntTime and ntFiles.
        factories = {
            'ntStart': ('(guConfig : Nat -> SpMap -> SpMap -> SpMap -> SpConfig)',
                        'fun (j : Nat) => guConfig zero (reg j) a (w j)'),
            'wkLive': ('(add : Nat -> Nat -> Nat) (alLit : W64 -> Nat) (ib04 ib7d : Nat) '
                       '(wkF : SpMap -> SpMap) (wkRam : SpMap -> SpMap -> SpMap) '
                       '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig)',
                       'eoCfg (add (alLit 0x3dd) ib04) (cons ib7d nil) (wkF u) (wkRam u m) d'),
        }
        # Keep both budgets symbolic, including the mixed successor branch.
        for module, proof, owner, sites in (
            ('Count', 'ntCount', 'ntWeave', (
                ('nsOnly j (succ n)', 'nsOnly j n'),
                ('nsOnly j (succ n)', 'nsOnly k (succ n)'),
                ('cons j (cons k', 'cons k (cons k'),
                ('cons j (cons k', 'cons j (cons j'))),
            ('Right', 'ntRight', 'ntWeave', (
                ('(nsOnly k)', '(nsOnly j)'),
                ('tail p', 'tail n'), ('tail p', 'tail (succ p)'),
                ('cons k (tail p)', 'tail p'))),
            ('Other', 'ntOther', 'ntWeave', (
                ('cons k (tail p)', 'cons p (tail p)'),
                ('cons j (cons k', 'cons n (cons k'),
                ('nsOnly j (succ n)', 'nsOnly zero (succ n)'))),
            ('Cases', 'ntClear', 'NtPair', (
                ('nsCount j q', 'nsCount k q'), ('nsCount k q', 'nsCount j q'),
                ('j q) n', 'j q) p'), ('k q) p', 'k q) n'),
                ('nsCount i q', 'nsCount j q'), ('i q) zero', 'i q) n'))),
            ('Positive', 'ntTime', 'wkLive', (
                ('cons ib7d nil', 'nil'), ('cons ib7d nil', 'cons ib7d (cons ib7d nil)'))),
            ('Positive', 'ntTime', 'guConfig', (('pc nil', 'pc (cons pc nil)'),)),
            ('Files', 'ntFiles', 'ntStart', (
                ('(reg j) a (w j)', 'a (reg j) (w j)'),
                ('a (w j)', '(w j) a'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Nautic' + module, proof, owner, *sites[0], factory=factories.get(owner), more=sites[1:])

    def test_switch_receipt_controls(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('NauticWorld', 'ntReceipt', 'theorem ntReceipt',
                  'erase n (@and_left', 'erase p (@and_left')
        self.pair('NauticEnd', 'ntTrans', 'theorem ntTrans', 'gaRam y', 'gaRam x',
                  more=(('mdPutPair mtLow mtLow a c', 'mdPutPair mtLow mtLow a b'),))

    def test_switch_receipt_operands(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct mismatches unfold histories or physical memory past the checker
        # budget. Check each real consumer with its operand factored out first.
        for module, proof, owner, sites in (
            ('NauticWorld', 'ntWorld', 'theorem ntWorld', (
                ('tickets @ P (fun (p', 'Nat', 'k j'),
                ('take n p u y @ h', 'SpMap', 'z u'))),
            ('NauticWorld', 'ntReceipt', 'theorem ntReceipt', (
                ('ntByCount a (w @) s t g m b k', 'Nat', 'k j'),
                ('ntByCount a (w j) s t g m b j q u @', 'SpMap', 'y h'))),
            ('NauticService', 'ntServe', 'theorem ntServe', (
                ('ntIso @ j', 'NbSteps', 's t'),
                ('ntTrans z @ E', 'SpConfig', 'e E'),
                ('msSeen z u y a @', 'SpMap', 'w m'))),
            ('NauticGoal', 'ntGrant', 'theorem ntGrant', (
                ('ntCan v s @ bill', 'NbSteps', 't bill'),
                ('NjLaw v @ t', 'NbSteps', 's t'))),
            ('NauticLoad', 'ntLink', 'theorem ntLink', (
                ('twin l a @ s', '(Nat -> SpMap)', 'w reg'),
                ('(send j) (@ j) (w j)', '(Nat -> SpMap)', 'reg w'))),
            ('NauticFocus', 'ntIso', 'theorem ntIso', (
                ('nsOnly j @', 'Nat', 'n j'),
                ('spRun (s j) @', 'Nat', 'n j'))),
            ('NauticCharge', 'ntBill', 'theorem ntBill', (
                ('nrPay ntView t j q @', 'SpMap', 'm a'),
                ('loVisible mtLow (nsView ntView t j q @', 'SpMap', 'm w'))),
            ('NauticBase', 'ntBill', 'NtServed', (
                ('NtLow a w u y @', 'SpHistory', 'h ref'),
                ('NrPaid ntView t j q @', 'SpMap', 'm w'))),
            ('MastSeen', 'msSeen', 'theorem msSeen', (
                ('msTables u @ m', 'SpMap', 'x m'),
                ('msArgs u y m w @', 'SpMap', 'x m'))),
        ):
            path = self.work / f'{module}.form'
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, kind, args in sites:
                with self.subTest(owner=owner, context=context):
                    old, new = args.split()
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    helper = f'def nrArg ({args} : {kind}) : {kind} := {old}\n\n'
                    wired = decl.replace(site, context.replace('@', f'(nrArg {args})'))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        root = 'NauticCharge' if module == 'NauticBase' else module
                        self.pair(root, proof, 'nrArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_paging_radix_controls(self):
        for module, proof, owner, sites, reject in (
            ('Bound', 'obBound', 'natDiv', (
                ('divR n m', 'divR m n'), ('divR n m', 'divR n n')), 'div_mod'),
            ('Flags', 'obFlagsOK', 'rzOrValue', (
                ('half x', 'x'), ('add x two', 'add x one')), 'obfWrite'),
            ('Count', 'obTwo', 'obFan', (('0x200', '0x100'),), None),
            ('Count', 'obStep', 'rzTiny', (('0x1000', '0x800'),), None),
            ('Linear', 'obLinear', 'rzCell', (
                ('mul i eight', 'mul i four'), ('mul i eight', 'i'),
                ('add b', 'add i')), 'oblOffset'),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Orbit' + module, proof, owner, *sites[0], more=sites[1:],
                          reject=reject)

    def test_paging_radix_wiring(self):
        # Concrete mismatches here normalize large page offsets or divisions.
        # Check each original closure first, then abstract only the operands.
        for module, proof, owner, params, expected, sites in (
            ('Large', 'obLarge', 'rzPage',
             '(add mul : Nat -> Nat -> Nat) (rzFirst rzChunk : Nat)',
             'add rzFirst (mul i rzChunk)', (
                 ('mul i rzChunk', 'mul i rzFirst'), ('add rzFirst', 'add rzChunk'))),
            ('Flags', 'obFlagsOK', 'obFlags',
             '(rzLess : Nat -> Nat -> Bit) (gjRw one three : Nat)',
             'pick Nat (rzLess p gjRw) one three', (
                 ('one three', 'three one'), ('one three', 'one one'),
                 ('rzLess p gjRw', 'rzLess gjRw p'))),
            ('Radix', 'obDirectory', 'obPage',
             '(natDiv : Nat -> Nat -> Nat) (rzTiny : Nat)', 'natDiv a rzTiny', (
                 ('a rzTiny', 'rzTiny a'), ('natDiv a rzTiny', 'a'))),
            ('Radix', 'obDirectory', 'obDir',
             '(natDiv : Nat -> Nat -> Nat) (rzChunk : Nat)', 'natDiv a rzChunk', (
                 ('a rzChunk', 'rzChunk a'), ('natDiv a rzChunk', 'a'))),
            ('Word', 'obDecode', 'ObValue',
             '(obFrame obTag obHi : Nat -> Nat)',
             'And (Eq Nat (obFrame e) base) (And (Eq Nat (obTag e) flags) (Eq Nat (obHi e) high))', (
                 ('(And (Eq Nat (obTag e) flags) (Eq Nat (obHi e) high))', '(Eq Nat (obTag e) flags)'),
                 ('(And (Eq Nat (obTag e) flags) (Eq Nat (obHi e) high))', '(Eq Nat (obHi e) high)'))),
            ('Word', 'obDecode', 'obFrame',
             '(rzPhys obPage obLo : Nat -> Nat)', 'rzPhys (obPage (obLo e))', (
                 ('obLo e', 'e'), ('rzPhys (obPage (obLo e))', 'obPage (obLo e)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Orbit' + module, proof, owner, *sites[0],
                          factory=(params, expected), more=sites[1:])

    def test_paging_decode_controls(self):
        for module, proof, owner, old, new, reject in (
            ('Prefix', 'odPrefix', 'odUpper', '0x100', '0x101', 'odpTop'),
            ('Chunk', 'odcTag', 'obWide', '0x83', '0x3', 'odcTag'),
            ('End', 'odHuge', 'obTop', '0x600', '0x601', 'obLimit'),
        ):
            with self.subTest(owner=owner):
                self.pair('Order' + module, proof, owner, old, new, reject=reject)

    def test_paging_decode_operands(self):
        # Concrete mismatches can normalize entire RAM words. Check the same
        # calls with symbolic operands, retaining each consuming proof.
        word = ('(srLoad : SpMap -> Nat -> Nat -> Nat) (rzCell : Nat -> Nat -> Nat) (eight : Nat)',
                'srLoad m (rzCell b i) eight')
        for module, proof, owner, factory, sites in (
            ('Parents', 'odParents', 'obWord', word, (
                ('b i)', 'i b)'), ('eight', 'i'))),
            ('Pointer', 'odPointer', 'obWord', word, (
                ('b i)', 'b (succ i))'), ('eight', 'four'))),
            ('Cell', 'odJoin', 'odNext',
             ('(add mul : Nat -> Nat -> Nat) (rzTiny : Nat)', 'add base (mul i rzTiny)'), (
                ('mul i rzTiny', 'mul i eight'), ('mul i', 'mul (succ i)'))),
            ('Cell', 'odJoinHigh', 'odBranch',
             ('(odNext : Nat -> Nat -> Nat) (odHigh rzTiny : Nat) (add : Nat -> Nat -> Nat)', 'odNext odHigh i'), (
                ('odHigh i', 'odHigh (succ i)'), ('odHigh i', 'odHigh zero'), ('odHigh i', '(add odHigh rzTiny) i'))),
            ('Prefix', 'odPrefix', 'obI',
             ('(natMod natDiv : Nat -> Nat -> Nat) (obGroup : Nat -> Nat) (obFan : Nat)',
              'natMod (natDiv (obGroup a) obFan) obFan'), (
                ('natDiv', 'natMod'), ('obGroup a', 'a'))),
            ('Rights', 'odRights', 'OdRights',
             ('(rzLess : Nat -> Nat -> Bit) (gjRw rzCode rzRo : Nat) (rzPhys obPage : Nat -> Nat) (And : Prop -> Prop -> Prop)',
              'And (Eq Bit (rzLess (rzPhys (obPage x)) gjRw) (rzLess x gjRw)) '
              '(And (Eq Bit (rzLess (rzPhys (obPage x)) rzCode) (rzLess x rzCode)) '
              '(Eq Bit (rzLess (rzPhys (obPage x)) rzRo) (rzLess x rzRo)))'), (
                ('x gjRw', 'x rzRo'), ('x rzCode', 'x gjRw'))),
            ('Leaf', 'odPage', 'obFlags',
             ('(rzLess : Nat -> Nat -> Bit) (gjRw rzRo one three : Nat)',
              'pick Nat (rzLess p gjRw) one three'), (
                ('p gjRw', 'p rzRo'), ('one three', 'three one'))),
            ('Chunk', 'odChunk', 'rzPage',
             ('(add mul : Nat -> Nat -> Nat) (rzFirst rzChunk : Nat)',
              'add rzFirst (mul i rzChunk)'), (
                ('mul i', 'mul (succ i)'), ('i rzChunk', 'i rzFirst'))),
            ('Flags', 'odHi', 'rzHigh',
             ('(rzLess : Nat -> Nat -> Bit) (rzCode rzRo rzNx zero : Nat)',
              'pick Nat (rzLess x rzCode) rzNx (pick Nat (rzLess x rzRo) zero rzNx)'), (
                ('zero rzNx', 'zero zero'), ('x rzCode', 'x rzRo'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Order' + module, proof, owner, *sites[0], factory, more=sites[1:])

    def test_paging_walk_controls(self):
        # Direct mismatches exhaust conversion through the concrete word loads.
        # Quantify the read, projections and next fold step, then recheck the
        # production theorem with the real operations supplied by quay_factory.
        read = '(obWord : SpMap -> Nat -> Nat -> Nat) (obFrame obTag obHi : Nat -> Nat) '
        wires = {
            'opRoot': (read + '(opGroup : SpMap -> ' + 'Nat -> ' * 8 + 'OpUse -> Nat)',
                       'let top := obWord m r p; opGroup m i j l d e (obFrame top) (obTag top) (obHi top) k'),
            'opGroup': (read + '(opDir : SpMap -> ' + 'Nat -> ' * 9 + 'OpUse -> Nat)',
                        'let table := obWord m b i; opDir m j l d e (obFrame table) t h (obTag table) (obHi table) k'),
            'opDir': (read + '(opFinish : SpMap -> ' + 'Nat -> ' * 10 + 'OpUse -> Nat)',
                      'let dir := obWord m b j; opFinish m l d e (obFrame dir) t h u v (obTag dir) (obHi dir) k'),
            'opFinish': (read + '(beq : Nat -> Nat -> Bit) (add : Nat -> Nat -> Nat)',
                         'let leaf := obWord m b l; pick Nat (beq w obWide) '
                         '(k (add b e) yes t h u v w y zero zero) '
                         '(k (add (obFrame leaf) d) no t h u v w y (obTag leaf) (obHi leaf))'),
        }
        for module, proof, owner, sites in (
            ('Root', 'opEntry', 'opRoot', (
                ('obWord m r p', 'obWord m r i'), ('obWord m r p', 'obWord m p r'), ('obFrame top', 'r'),
                ('obTag top', 'obHi top'), ('obHi top', 'obTag top'))),
            ('Pointer', 'opTable', 'opGroup', (
                ('obWord m b i', 'obWord m b j'), ('obFrame table', 'b'),
                ('obTag table', 't'), ('obHi table', 'h'))),
            ('Branch', 'opLevel', 'opDir', (
                ('obWord m b j', 'obWord m b l'), ('obFrame dir', 'b'),
                ('obTag dir', 'u'), ('obHi dir', 'v'))),
            ('Last', 'opTiny', 'opFinish', (
                ('obWord m b l', 'obWord m b d'), ('obFrame leaf', 'b'),
                ('obTag leaf', 'w'), ('obHi leaf', 'y'),
                ('no t h u v w y', 'no t h u v w v'))),
            ('Last', 'opHuge', 'opFinish', (
                ('beq w obWide', 'beq u obWide'), ('add b e', 'add b d'),
                ('yes t h', 'no t h'), ('y zero zero', 'y w zero'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Open' + module, proof, owner, *sites[0], more=sites[1:], factory=wires[owner])

    def test_paging_effective_bits(self):
        self.pair('OwlAlias', 'owDirect', 'owP', 'bit0 t', 'bit0 (half t)', reject='owaFlags')
        self.pair('OwlAlias', 'owDirect', 'owW', 'half t', 't', reject='owaFlags')
        self.pair('OwlLow', 'owSmall', 'owU', 'half (half t)', 'half t', reject='owlSplit')
        self.pair('OwlLow', 'owSmall', 'owMeet', 'take a b', 'take a g', more=(
            ('take c d', 'take c g'),
            ('take e f', 'take e g'),
            ('take g h', 'take e f'),
        ), reject='owlSplit')
        self.pair('OwlHuge', 'owLarge', 'owMeet', 'wide yes', 'wide (take g h)',
                  reject='owhVisit')
        self.pair('OwlAlias', 'owDirect', 'owMeet', 'take e f', 'take e d', reject='owaVisit')

    def test_paging_effective_paths(self):
        self.pair('OwlRecord', 'owVisit', 'theorem owVisit', 'eq owPhysical', 'eq owDepth', more=(
            ('eq (owMeet owU)', 'eq (owMeet owP)'),
            ('eq (owMeet owW)', 'eq (owMeet owX)'),
        ))

        # Abstract costly address arithmetic, keeping each full consumer proof.
        self.pair('OwlProtect', 'owStore', 'owWritable', 'rzLess x gjRw', 'rzLess gjRw x',
                  ('(notB : Bit -> Bit) (rzLess : Nat -> Nat -> Bit) (gjRw : Nat)',
                   'notB (rzLess x gjRw)'))
        self.pair('OwlFetch', 'owFetch', 'owCode', 'rzLess x rzRo', 'rzLess x rzCode',
                  ('(andB : Bit -> Bit -> Bit) (notB : Bit -> Bit) (rzLess : Nat -> Nat -> Bit) '
                   '(rzCode rzRo : Nat)', 'andB (notB (rzLess x rzCode)) (rzLess x rzRo)'),
                  more=(('rzLess x rzCode', 'rzLess rzCode x'),))
        self.pair('OwlGrant', 'owGrant', 'OwPage', 'opWalk r m a', 'opWalk r m x',
                  ('(maReal : Nat -> SpMap -> Nat -> Nat) (opWalk : Nat -> SpMap -> Nat -> OpUse -> Nat) '
                   '(OwVisit : Nat -> (OpUse -> Nat) -> Nat -> Bit -> Bit -> Prop) (owWritable : Nat -> Bit)',
                   'And (Eq Nat (maReal r m a) x) (OwVisit x (opWalk r m a) n (owWritable x) e)'),
                  more=(('maReal r m a', 'maReal r m x'), ('owWritable x', 'owWritable a')))
        self.pair('OwlSpan', 'owSpan', 'maKernel', 'w a n', 'w n a',
                  ('(gjKernel : Nat -> Nat -> Nat -> Bit -> Nat -> Nat -> Bit) (gjHigh gjPages gjRw : Nat)',
                   'gjKernel gjHigh gjPages gjRw w a n'),
                  more=(('gjRw w', 'gjRw no'), ('gjPages gjRw', 'gjPages gjHigh')))
        self.pair('OwlLayout', 'owLayout', 'OwLayout', '(add gjHigh x) x', 'x x',
                  ('(OwPage : Nat -> SpMap -> Nat -> Nat -> Nat -> Bit -> Prop) (add : Nat -> Nat -> Nat) '
                   '(gjHigh gjPages asFloor : Nat) (owCode : Nat -> Bit) (owHighCost : Nat -> Nat) (Lt : Nat -> Nat -> Prop) (And : Prop -> Prop -> Prop)',
                   'And (forall (x : Nat), Lt x asFloor -> OwPage r m x x four (owCode x)) '
                   '(forall (x : Nat), Lt x gjPages -> OwPage r m (add gjHigh x) x (owHighCost x) no)'),
                  more=(('owHighCost x) no', 'owHighCost x) (owCode x)'),))

    def test_paging_compare(self):
        # Concrete mismatch normalization exhausts the checker on the page ranges.
        # Keep each consumer and specialize the symbolic body at its actual inputs.
        fixed = ('(cons : Nat -> NList -> NList) (val : N -> Nat) '
                 '(rzkB9 rzkB13 rzkB16 rzkB18 rzkB11 rzkB19 rzkB21 rzkB22 rzkB25 rzkB27 : N)',
                 'cons (val rzkB9) (cons (val rzkB13) (cons (val rzkB16) (cons (val rzkB18) '
                 '(cons (val rzkB11) (cons (val rzkB19) (cons (val rzkB21) (cons (val rzkB22) '
                 '(cons (val rzkB25) (cons (val rzkB27) nil)))))))))')
        for module, proof, owner, factory, sites in (
            ('Pair', 'okMatch', 'okWord', None, (
                ('srLoad u d', 'srLoad m d'), ('srLoad m d', 'srLoad u d'))),
            ('Row', 'okRowAt', 'okRow', None, (
                ('rzCell b i', 'rzCell i b'), ('rzCell b i', 'rzCell b (succ i)'))),
            ('Transfer', 'okComplete', 'okAll', (
                '(andB : Bit -> Bit -> Bit) (okEach : (Nat -> Bit) -> NList -> Bit) '
                '(okRow : (Nat -> Bit) -> Nat -> Nat -> Bit) (okFixed : NList) '
                '(rzSmall rzPages rzLarge rzHuge : Nat)',
                'andB (okEach f okFixed) (andB (okRow f rzSmall rzPages) (okRow f rzLarge rzHuge))'), (
                ('okEach f okFixed', 'okEach f nil'),
                ('rzSmall rzPages', 'rzLarge rzPages'), ('rzLarge rzHuge', 'rzSmall rzHuge'),
                ('rzSmall rzPages', 'rzSmall rzHuge'), ('rzLarge rzHuge', 'rzLarge rzPages'))),
            ('Check', 'okCheck', 'okFixed', fixed, (
                ('rzkB9', 'rzkB13'), ('rzkB11', 'rzkB19'),
                ('rzkB16', 'rzkB18'), ('rzkB27', 'rzkB25'))),
            ('Transfer', 'okTransfer', 'okSame', (
                '(okAll : (Nat -> Bit) -> Bit) (okWord : SpMap -> SpMap -> Nat -> Bit)',
                'okAll (okWord m u)'), (
                ('okWord m u', 'okWord m m'), ('okWord m u', 'okWord u u'))),
            ('Change', 'okChange', 'OkChange', (
                '(Lt : Nat -> Nat -> Prop) (add : Nat -> Nat -> Nat) (OkSlot : Nat -> Prop) '
                '(okWord : SpMap -> SpMap -> Nat -> Bit) (Same : Bit -> Bit -> Prop)',
                'forall (P : Prop), (forall (d i : Nat), OkSlot d -> Lt i eight -> Same (okWord m u d) no -> '
                '(Eq Nat (u (add d i)) (m (add d i)) -> Falsity) -> P) -> P'), (
                ('Lt i eight', 'Lt i d'), ('u (add d i)', 'u d'), ('m (add d i)', 'm d'))),
            ('Final', 'okLast', 'OkLast', (
                '(maReal : Nat -> SpMap -> SpMap) (mnAfter : Nat -> SpMap -> Nat -> Nat -> Nat -> SpMap) '
                '(MbFinal : SpMap -> Nat -> Nat -> Nat -> Prop) (add : Nat -> Nat -> Nat)',
                'let loc := maReal r m; let out := mnAfter r m b n x; forall (P : Prop), '
                '(forall (i : Nat), MbFinal loc b n i -> Eq Nat (loc (add b i)) p -> '
                'Eq Nat (u p) (out (add b i)) -> P) -> P'), (
                ('u p', 'm p'), ('out (add b i)', 'out b'), ('loc (add b i)', 'loc b'))),
            ('Count', 'okWords', 'okFixed', fixed, (('cons (val rzkB27) nil', 'nil'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Oak' + module, proof, owner, *sites[0], factory=factory, more=sites[1:])

    def test_paging_store_controls(self):
        self.pair('OceanPost', 'ocPost', 'nsPost', '=> d)', '=> c)')

        # Check the actual specialization, then reject operand errors symbolically
        # rather than normalizing concrete page walks and RAM comparisons.
        for module, proof, owner, params, expected, sites in (
            ('OceanReady', 'ocMove', 'ocMatch',
             '(andB : Bit -> Bit -> Bit) (beq : Nat -> Nat -> Bit) (ocRoot : GxPublic Nat -> SpConfig -> '
             'Nat) (okSame : SpMap -> SpMap -> Bit) (gaRam : SpConfig -> SpMap)',
             'andB (beq (ocRoot root e) (ocRoot root c)) (okSame (gaRam c) (gaRam e))',
             (('root e)', 'root c)'),
              ('gaRam e', 'gaRam c'),
              ('gaRam c', 'gaRam e'),)),
            ('OceanClear', 'ocClear', 'GvClear',
             '(Holds : Bit -> Prop) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig)',
             'forall (i : Nat), Lt i n -> Holds (test (gvAfter s c i))',
             (('gvAfter s c i', 'gvAfter s c n'),)),
            ('OceanClear', 'ocAcross', 'ocTest',
             '(andB : Bit -> Bit -> Bit) (ocPass : LoView -> GxPublic Nat -> GvProbe -> SpConfig -> Bit) '
             '(ocMatch : GxPublic Nat -> SpConfig -> SpConfig -> Bit) (gvAfter : SpStep -> SpConfig -> '
             'Nat -> SpConfig)',
             'andB (ocPass v root a c) (ocMatch root c (gvAfter t c one))',
             (('gvAfter t c one', 'gvAfter t c zero'),
              ('root a c)', 'root a (gvAfter t c one))'),)),
            ('OceanSpan', 'ocHere', 'OcSpan',
             '(Lt : Nat -> Nat -> Prop) (OcByte : LoView -> Nat -> SpMap -> Bit -> Nat -> Prop) (add : '
             'Nat -> Nat -> Nat)',
             'forall (i : Nat), Lt i n -> OcByte v r m w (add a i)',
             (('add a i', 'add a n'),
              ('Lt i n', 'Lt i a'),)),
            ('OceanUser', 'ocOutside', 'MaLeaf',
             '(adRegion : Nat -> Bit) (maOffset : Nat -> Nat) (gmPhys : SpMap -> Nat -> Nat -> SpMap) '
             '(GmPage : LoView -> Nat -> SpMap -> Bit -> Nat -> Prop) (maReal : Nat -> SpMap -> SpMap) '
             '(maSeen : LoView -> LoView) (aiBase : Nat -> Nat) (maMemory : SpMap -> SpMap) (And : Prop '
             '-> Prop -> Prop) (Holds : Bit -> Prop)',
             'Holds (adRegion j) -> And (GmPage (maSeen v) r (maMemory m) w (aiBase j)) (Eq Nat (maReal '
             'r m j) (gmPhys (maMemory m) r (aiBase j) (maOffset j)))',
             (('maOffset j', 'j'),
              ('adRegion j', 'adRegion r'),)),
            ('OceanUser', 'ocOutside', 'GmPage',
             '(And : Prop -> Prop -> Prop) (Lt Le : Nat -> Nat -> Prop) (asFloor asPage : Nat) '
             '(GmResident : LoView -> Nat -> SpMap -> Bit -> Nat -> Prop) (gmPhys : SpMap -> Nat -> Nat '
             '-> SpMap) (gjPages : Nat)',
             'And (GmResident v root m w p) (forall (j : Nat), Lt j asPage -> And (Le asFloor (gmPhys m '
             'root p j)) (Lt (gmPhys m root p j) gjPages))',
             (('asFloor', 'p'),
              ('Lt j asPage', 'Lt j p'),)),
            ('OceanWrite', 'ocWrite', 'MbFinal',
             '(And : Prop -> Prop -> Prop) (Lt : Nat -> Nat -> Prop) (add : Nat -> Nat -> Nat)',
             'And (Lt i k) (forall (j : Nat), Lt i j -> Lt j k -> Eq Nat (loc (add a j)) (loc (add a i)) '
             '-> Falsity)',
             (('loc (add a j)', 'add a j'),
              ('Lt i j', 'Lt j i'),)),
            ('OceanWrite', 'ocWrite', 'OcWriting',
             '(And : Prop -> Prop -> Prop) (add : Nat -> Nat -> Nat) (maReal : Nat -> SpMap -> SpMap) '
             '(mnAfter : Nat -> SpMap -> Nat -> Nat -> Nat -> SpMap) (OwGrant : Nat -> SpMap -> Bit -> '
             'Nat -> Prop) (okWord : SpMap -> SpMap -> Nat -> Bit) (MbFinal : SpMap -> Nat -> Nat -> Nat '
             '-> Prop) (asFloor : Nat) (OkSlot : Nat -> Prop)',
             'let p := add cell i; let a := add d j; let loc := maReal r m; And (OkSlot cell) (And (Lt i '
             'eight) (And (Same (okWord m u cell) no) (And (Eq Nat (u p) (m p) -> Falsity) (And (Lt p '
             'asFloor) (And (MbFinal loc d n j) (And (Eq Nat (loc a) p) (And (Eq Nat (u p) (mnAfter r m '
             'd n x a)) (And (Holds (v p)) (OwGrant r m yes a)))))))))',
             (('add cell i', 'add cell j'),
              ('maReal r m', 'maReal r u'),
              ('mnAfter r m d n x a', 'mnAfter r m d n x p'),)),
            ('OceanDamage', 'ocDamage', 'ocRoot',
             '(zero : Nat)',
             'gxPublic Nat root c',
             (('gxPublic Nat root c', 'zero'),)),
            ('OceanDamage', 'ocDamage', 'OcDamage',
             '(gvTry : MeTag -> Nat -> Nat -> Nat -> GvAsk) (MnStore : Nat -> SpMap -> SpMap -> Nat -> '
             'Nat -> Nat -> Prop) (OcWriting : LoView -> Nat -> SpMap -> SpMap -> Nat -> Nat -> Nat -> '
             'Nat -> Nat -> Nat -> Prop) (meWrite : MeTag -> Nat -> Nat)',
             'forall (G : Prop), (forall (t : MeTag) (a d k x cell i j : Nat), Eq GvAsk q (gvTry t a d '
             'k) -> MnStore r m u d (meWrite t k) x -> OcWriting v r m u d (meWrite t k) x cell i j -> '
             'G) -> G',
             (('gvTry t a d k', 'gvTry t d a k'),)),
            ('OceanPlace', 'ocLimit', 'OkSlot',
             '(Holds : Bit -> Prop)',
             'forall (f : Nat -> Bit), Holds (okAll f) -> Holds (f d)',
             (('f d)', 'f (succ d))'),)),
            ('OceanTen', 'ocFixed', 'okFixed',
             '(cons : Nat -> NList -> NList) (val : N -> Nat) (rzkB9 rzkB13 rzkB16 rzkB18 rzkB11 rzkB19 '
             'rzkB21 rzkB22 rzkB25 rzkB27 : N)',
             'cons (val rzkB9) (cons (val rzkB13) (cons (val rzkB16) (cons (val rzkB18) (cons (val '
             'rzkB11) (cons (val rzkB19) (cons (val rzkB21) (cons (val rzkB22) (cons (val rzkB25) (cons '
             '(val rzkB27) nil)))))))))',
             (('rzkB9', 'rzkB13'),)),
            ('OceanRows', 'ocRows', 'rzCell',
             '(add mul : Nat -> Nat -> Nat)',
             'add b (mul i eight)',
             (('mul i eight', 'mul b eight'),)),
            ('OceanWrite', 'ocCap', 'okAll',
             '(andB : Bit -> Bit -> Bit) (okRow : (Nat -> Bit) -> Nat -> Nat -> Bit) (rzSmall rzLarge : '
             'Nat) (okEach : (Nat -> Bit) -> NList -> Bit) (okFixed : NList) (rzPages rzHuge : Nat)',
             'andB (okEach f okFixed) (andB (okRow f rzSmall rzPages) (okRow f rzLarge rzHuge))',
             (('rzSmall rzPages', 'rzLarge rzPages'),)),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_paging_monitor_controls(self):
        # Use symbolic operands where unfolding the machine exhausts the checker.
        # pair also checks the original closure and its concrete specialization.
        wires = {
            'OaEvery': (
                '(Le : Nat -> Nat -> Prop) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (MkFree : DdFetch '
                '-> SeImage -> SpStep -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> '
                'Nat -> Prop) (OaStep : LoView -> GxPublic Nat -> GvProbe -> SpStep -> SpConfig -> Prop)',
                'forall (k : Nat), Le k j -> And (MkFree d i s t bill a v root c k) (OaStep v root a t (gvAfter '
                't c k))',
            ),
            'OaStart': (
                '(Le : Nat -> Nat -> Prop) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (OcReady : '
                'GxPublic Nat -> SpConfig -> Prop)',
                'forall (j : Nat), Le j n -> OcReady root (gvAfter t c j)',
            ),
            'OaClean': (
                '(OaStart : GxPublic Nat -> SpStep -> SpConfig -> Nat -> Prop) (GvClear : SpStep -> (SpConfig -> '
                'Bit) -> SpConfig -> Nat -> Prop) (ocPass : LoView -> GxPublic Nat -> GvProbe -> SpConfig -> '
                'Bit)',
                'And (GvClear t (ocPass v root a) c n) (OaStart root t c n)',
            ),
            'OaReport': (
                '(GvEqual : SpStep -> SpStep -> SpConfig -> Nat -> Prop) (Lt : Nat -> Nat -> Prop) (VsLeast : '
                'SpStep -> (SpConfig -> Bit) -> SpConfig -> Nat -> Nat -> Prop) (ocTest : LoView -> GxPublic Nat '
                '-> GvProbe -> SpStep -> SpConfig -> Bit) (OaLimit : LoView -> GxPublic Nat -> GvProbe -> '
                'SpStep -> SpConfig -> Nat -> Nat -> Prop) (OaEvery : DdFetch -> SeImage -> SpStep -> SpStep -> '
                'SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Nat -> Prop) (OaStop : LoView -> '
                'GxPublic Nat -> GvProbe -> SpStep -> SpStep -> SpConfig -> Nat -> Nat -> Prop)',
                'And (VsLeast t (ocTest v root a t) c n j) (And (OaLimit v root a t c n j) (And (GvEqual s t c '
                'j) (And (OaEvery d i s t bill a v root c j) (Lt j n -> OaStop v root a s t c n j))))',
            ),
            'OaStop': (
                '(GvStopped : SpConfig -> SpTick -> Prop) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
                '(OaLost : LoView -> GxPublic Nat -> GvProbe -> SpConfig -> SpConfig -> Prop) (ocPass : LoView '
                '-> GxPublic Nat -> GvProbe -> SpConfig -> Bit) (GvAbort : SpConfig -> SpConfig -> Prop)',
                'let x := gvAfter t c j; let b := ocPass v root a x; Or (And (Same b no) (And (GvStopped x (s '
                'x)) (GvAbort x (gvAfter s c n)))) (And (Holds b) (OaLost v root a x (gvAfter t x one)))',
            ),
            'GvAbort': (
                '(gaBad : SpConfig -> Bit) (GbuDone : SpConfig -> Prop)',
                'And (Eq SpState (gvState d) (gvState c)) (And (GbuDone d) (Holds (gaBad d)))',
            ),
            'OaLost': (
                '(ocRoot : GxPublic Nat -> SpConfig -> Nat) (OcDamage : LoView -> Nat -> SpMap -> SpMap -> '
                'GvAsk -> Prop) (gaRam : SpConfig -> SpMap) (okSame : SpMap -> SpMap -> Bit) (OcReady : '
                'GxPublic Nat -> SpConfig -> Prop)',
                'let r := ocRoot root c; let m := gaRam c; let u := gaRam e; let change := Same (okSame m u) '
                'no; let ne := Eq Nat (ocRoot root e) r -> Falsity; And (OcReady root e -> Falsity) (And (Or ne '
                'change) (change -> OcDamage v r m u (a c)))',
            ),
            'MkFree': (
                '(MnIssue : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Prop) (GvStopped : '
                'SpConfig -> SpTick -> Prop) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (gvTest : '
                'SxPermit -> GvProbe -> SpConfig -> Bit) (mdGate : LoView -> GxPublic Nat -> SxPermit) (spRun : '
                'SpStep -> Nat -> SpConfig -> SpHistory) (MkStable : LoView -> SpConfig -> SpConfig -> Prop) '
                '(MkChecked : DdFetch -> SeImage -> SpStep -> SpStep -> GxPublic Nat -> SpConfig -> Prop)',
                'let end := gvAfter t c n; let test := gvTest (mdGate v root) a; And (Eq SpHistory (spRun t n '
                'c) (spRun bill n c)) (And (MkStable v c end) (And (MkChecked d i s bill root end) (And (Holds '
                '(test end) -> MnIssue t a v root end) (Same (test end) no -> GvStopped end (s end)))))',
            ),
            'OaStep': (
                '(OwLayout : Nat -> SpMap -> Prop) (OcPair : LoView -> Nat -> SpMap -> GvAsk -> Prop) (gaRam : '
                'SpConfig -> SpMap) (ocRoot : GxPublic Nat -> SpConfig -> Nat) (ocPass : LoView -> GxPublic Nat '
                '-> GvProbe -> SpConfig -> Bit) (MnIssue : SpStep -> GvProbe -> LoView -> GxPublic Nat -> '
                'SpConfig -> Prop) (obRoot : Nat)',
                'let m := gaRam c; let r := ocRoot root c; And (OwLayout r m) (Holds (ocPass v root a c) -> And '
                '(MnIssue t a v root c) (OcPair v r m (a c)))',
            ),
            'OaLimit': (
                '(Lt : Nat -> Nat -> Prop) (vsScan : SpStep -> (SpConfig -> Bit) -> Nat -> SpConfig -> Nat) '
                '(OaClean : LoView -> GxPublic Nat -> GvProbe -> SpStep -> SpConfig -> Nat -> Prop) (ocTest : '
                'LoView -> GxPublic Nat -> GvProbe -> SpStep -> SpConfig -> Bit)',
                'let clean := OaClean v root a t c n; And (Eq Nat j n -> clean) (And (clean -> Eq Nat j n) (Lt '
                'j n -> forall (k : Nat), Lt j k -> Eq Nat (vsScan t (ocTest v root a t) k c) j))',
            ),
        }
        for module, proof, owner, sites in (
            ('Scope', 'oaPaths', 'OaEvery', (
                ('Le k j', 'Lt k j'), ('gvAfter t c k', 'gvAfter s c k'))),
            ('Hold', 'oaHold', 'OaStart', (
                ('Le j n', 'Lt j n'), ('gvAfter t c j', 'gvAfter t c n'))),
            ('Back', 'oaBack', 'OaClean', (
                ('OaStart root t c n', 'OaStart root t c zero'),)),
            ('Before', 'oaBefore', 'VsLeast', (
                ('Lt j n', 'Le j n'), ('gvAfter s c j', 'gvAfter s c n'))),
            ('Report', 'oaReport', 'OaReport', (
                ('GvEqual s t c j', 'GvEqual s t c n'), ('Lt j n', 'Le j n'))),
            ('Stop', 'oaStop', 'OaStop', (
                ('GvStopped x (s x)', 'GvStopped x (t x)'),
                ('gvAfter t x one', 'gvAfter s x one'))),
            ('Abort', 'oaAbort', 'GvAbort', (
                ('gaBad d', 'gaBad c'), ('GbuDone d', 'GbuDone c'))),
            ('Loss', 'oaLost', 'OaLost', (
                ('ocRoot root e', 'ocRoot root c'), ('a c', 'a e'))),
            ('Free', 'oaFree', 'MkFree', (
                ('MnIssue t', 'MnIssue bill'), ('(s end)', '(t end)'))),
            ('Pair', 'oaStep', 'OaStep', (
                ('OwLayout r m', 'OwLayout obRoot m'), ('OcPair v r', 'OcPair v obRoot'))),
            ('Limit', 'oaLimit', 'OaLimit', (
                ('Eq Nat j n -> clean', 'Le j n -> clean'), ('Lt j k', 'Lt n k'),
                ('k c) j', 'k c) n'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Oar' + module, proof, owner, *sites[0], more=sites[1:],
                          factory=wires.get(owner))

    def test_paging_resume_boot(self):
        (self.work / 'ElfPayload.form').touch()
        # Keep the actual resume proofs as roots. Comparing mismatched concrete
        # histories exhausts fuel, so check wiring before specializing each body.
        # Group the applied result type for the factory’s Eq argument.
        base = self.work / "MastBase.form"
        base.write_text(base.read_text().replace("def msRoot : GxPublic Nat :=",
                                                 "def msRoot : (GxPublic Nat) :="))
        run = ('(mdRun : DdFetch -> SxPermit -> GxPublic Nat -> GxDevice -> '
               '(SpConfig -> Bit) -> GxInterrupt -> SpStep)')
        for module, proof, owner, params, expected, sites in (
            ('Start', 'oiStart', 'msRoot', '(four : Nat)',
             'fun (pc : Nat) (a : NList) (r w : SpMap) => w four', (
                 ('w four', 'r four'), ('w four', 'w (succ four)'), ('w four', 'w pc'))),
            ('Start', 'oiStart', 'wkLive',
             '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
             '(wkF : SpMap -> SpMap) (wkRam : SpMap -> SpMap -> SpMap)',
             'eoCfg (add (alLit 0x3dd) ib04) (cons ib7d nil) (wkF u) (wkRam u m) d', (
                 ('wkRam u m', 'wkRam u d'), ('wkF u', 'wkF d'), ('m) d', 'm) m'))),
            ('Loaded', 'oiLoaded', 'gvAfter',
             '(shFinal : SpHistory -> SpConfig) (spRun : SpStep -> Nat -> SpConfig -> SpHistory)',
             'shFinal (spRun s i c)', (('s i c', 's zero c'), ('s i c', 's (succ i) c'))),
            ('State', 'oiAt', 'opWalk',
             '(opRoot : Nat -> SpMap -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> OpUse -> Nat) '
             '(obI obJ obK obL : Nat -> Nat) (natMod : Nat -> Nat -> Nat) (rzTiny rzChunk : Nat)',
             'opRoot r m (obI a) (obJ a) (obK a) (obL a) (natMod a rzTiny) (natMod a rzChunk) k', (
                 ('opRoot r m', 'opRoot a m'), ('obJ a', 'obI a'), ('obL a', 'obK a'))),
            ('Claim', 'oiClaim', 'mdRun',
             '(mdIssue : DdFetch -> SxPermit -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
             'Nat -> SpConfig -> SpTick)',
             'fun (c : SpConfig) => mdIssue d p dev irq send (gxPublic Nat root c) c', (
                 ('(gxPublic Nat root c)', 'zero'), ('dev irq send', 'dev (fun (x : SpConfig) => no) send'))),
            ('Offer', 'oiOffer', 'mdAsk',
             '(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
             '(gePC : Nat) (mdInput : Nat -> SpConfig -> SpConfig)',
             'fun (c : SpConfig) => vsProbe d gePC dev irq send (mdInput (gxPublic Nat root c) c)', (
                 ('(mdInput (gxPublic Nat root c) c)', 'c'), ('d gePC', 'd zero'))),
            ('Land', 'oiLand', 'guConfig', '(spstate : SpMap -> SpMap -> SpMap -> SpState)',
             'spconfig pc nil (spstate r m w) no no', (
                 ('r m w)', 'r w m)'), ('r m w)', 'm r w)'))),
            ('Install', 'oiLink', 'ndStep', run + ' (mdGate : LoView -> GxPublic Nat -> SxPermit)',
             'fun (j : Nat) => mdRun d (mdGate (v j) (r j)) (r j) (dev j) (gxPublic Bit (en j)) (send j)', (
                 ('(v j)', '(v zero)'), ('(r j))', '(r zero))'), ('dev j', 'dev zero'))),
            ('Install', 'oiLink', 'ndFree', run,
             'fun (j : Nat) => mdRun d gvAll (r j) (dev j) (gxPublic Bit (en j)) (send j)', (
                 ('r j', 'r zero'), ('send j', 'send zero'))),
        ):
            with self.subTest(module=module, owner=owner):
                self.pair('Oil' + module, proof, owner, *sites[0], more=sites[1:],
                          factory=(params, expected))

    def test_paging_both_controls(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('OilCounts', 'oiCounts', 'theorem oiCounts', 'j q) n;', 'k q) n;',
                  more=(('k q) p;', 'j q) p;'),))
        self.pair('OilTicket', 'oiTicket', 'theorem oiTicket',
                  'same n (le_refl', 'same j (le_refl')
        # Keep machine operations symbolic on mismatches. pair first checks
        # each concrete Oil proof, then checks it again through yqBody.
        config = '(guConfig : Nat -> SpMap -> SpMap -> SpMap -> SpConfig)'
        start = 'fun (j : Nat) => guConfig zero (reg j) a (w j)'
        for module, proof, owner, params, expected, sites in (
            ('Seen', 'oiSeen', 'NtServed',
             '(ntView : NbViews) (nsView : NbViews -> NbSteps -> Nat -> NList -> SpMap -> NbFiles -> SpHistory) '
             '(spRun : SpStep -> Nat -> SpConfig -> SpHistory) (nsCount : Nat -> NList -> Nat) '
             '(mtLow : LoView) (LoVisible : LoView -> SpHistory -> SpHistory -> Prop) '
             '(NrPaid : NbViews -> NbSteps -> Nat -> NList -> SpMap -> NbFiles -> SpHistory -> Prop) '
             '(NtLow : SpMap -> SpMap -> SpMap -> SpMap -> SpHistory -> Prop)',
             'let h := nsView ntView t j q m b; let ref := spRun (t j) (nsCount j q) (b j); '
             'And (LoVisible mtLow h ref) (And (NrPaid ntView t j q m b ref) (NtLow a w u y h))', (
                 ('q m b;', 'q a b;'), ('q m b ref', 'q w b ref'))),
            ('Copy', 'oiCopy', 'GbAt',
             '(gbRead : Nat -> Nat -> SpMap -> NList) (siLength : NList -> Nat)',
             'Eq NList (gbRead b (siLength a) m) a', (
                 ('gbRead b', 'gbRead zero'), ('(siLength a)', 'b'))),
            ('Raw', 'oiRaw', 'ntStart', config, start, (
                ('(reg j)', '(w j)'), ('(w j)', '(reg j)'))),
            ('Twin', 'oiPair', 'OiBoth',
             '(OiAt : DdFetch -> SeImage -> LrActions -> SpConfig -> Prop) '
             '(oiFinish : NbSteps -> SpMap -> NbFiles -> Nat -> NList -> SpConfig)',
             'And (OiAt d i plan (oiFinish t m b j q)) (OiAt d i plan (oiFinish t m b k q))', (
                 ('m b j q', 'm b k q'), ('m b k q', 'm b j q'),
                 ('m b j q', 'm b j nil'), ('m b k q', 'm b k nil'))),
            ('Twin', 'oiTwin', 'NbRAM',
             '(NbBase : SpMap -> SpMap -> Prop) (RyRam : SpMap -> Prop)',
             'And (NbBase a m) (RyRam m)', (
                 ('NbBase a m', 'NbBase m a'), ('RyRam m', 'RyRam a'))),
            ('Arrive', 'oiArrive', 'oiFinish',
             '(ntView : NbViews) (nsView : NbViews -> NbSteps -> Nat -> NList -> SpMap -> NbFiles -> SpHistory) '
             '(shFinal : SpHistory -> SpConfig)', 'shFinal (nsView ntView t j q m b)', (
                 ('t j q', 't zero q'), ('t j q', 't j nil'))),
            ('Hold', 'oiHold', 'OiMemory',
             '(gePC : Nat) (GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
             '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig)',
             'forall (j n : Nat), GdLoaded gePC l (gvAfter (s j) (b j) n)', (
                 ('(s j)', '(s n)'), ('(b j)', '(b n)'))),
            ('Protect', 'oiProtect', 'ntStart', config, start, (
                ('(reg j) a', '(reg j) (reg j)'), ('a (w j)', 'a (w zero)'))),
            # Reject substituting image RAM for scheduled RAM independently
            # at each endpoint of the physical receipt.
            ('Two', 'oiTwo', 'NtReceipt',
             '(ntView : NbViews) (NvAll : NbViews -> NbSteps -> NvPay -> NList -> SpMap -> NbFiles -> Prop) '
             '(NvErase : NbViews -> NbSteps -> NbSteps -> NList -> SpMap -> NbFiles -> Prop) '
             '(NtServed : SpMap -> SpMap -> NbSteps -> SpMap -> NbFiles -> Nat -> NList -> SpMap -> SpMap -> Prop)',
             'And (NvAll ntView s g q m b) (And (NvErase ntView s t q m b) (And (NvErase ntView t bill q m b) '
             '(And (NtServed a (w j) t m b j q u y) (NtServed a (w k) t m b k q z h))))', (
                 ('t m b j', 't a b j'), ('t m b k', 't a b k'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Oil' + module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_paging_fetch_controls(self):
        # Direct mismatches normalize the walk and machine to exhaustion. Check
        # each real proof before and after lifting, then reject the changed wire.
        (self.work / 'ElfPayload.form').touch()
        self.pair('OvenBytes', 'oxBytes', 'oxRead',
                  'm (opWalk r m p owPhysical)', 'm p',
                  ('(opWalk : Nat -> SpMap -> Nat -> OpUse -> Nat) (owPhysical owDepth : OpUse)',
                   'fun (p : Nat) => m (opWalk r m p owPhysical)'),
                  more=(('r m p', 'r m r'), ('owPhysical', 'owDepth')))
        self.pair('OvenCases', 'oxFields', 'OxFields',
                  'owWritable x) no', 'owWritable x) yes',
                  ('(obFlags rzHigh : Nat -> Nat) '
                   '(And : Prop -> Prop -> Prop) (Le Lt : Nat -> Nat -> Prop) (owWritable owCode : Nat '
                   '-> Bit) (Holds : Bit -> Prop) (three gjRw rzCode rzRo : Nat)',
                   'And (Le (obFlags x) three) (And (Eq Nat (obFlags x) three -> Le gjRw x) (And (Eq '
                   'Nat (rzHigh x) zero -> And (Le rzCode x) (Lt x rzRo)) (And (Holds (owWritable x) -> '
                   'Le gjRw x) (Holds (owCode x) -> And (Le rzCode x) (And (Lt x rzRo) (Eq Bit '
                   '(owWritable x) no))))))'),
                  more=(('owCode x', 'owWritable x'), ('obFlags x) three)', 'obFlags x) gjRw)')))
        self.pair('OvenReach', 'oxReach', 'OxReach',
                  'Lt j (sySize l)', 'Le j (sySize l)',
                  ('(Le Lt : Nat -> Nat -> Prop) (add : Nat -> Nat -> Nat) (sySize : SiImage -> Nat) '
                   '(gePC rzCode rzRo : Nat)',
                   'forall (j : Nat), Lt j (sySize l) -> And (Le rzCode (add gePC j)) (Lt (add gePC j) '
                   'rzRo)'),
                  more=(('Lt (add gePC j)', 'Le (add gePC j)'), ('sySize l', 'succ (sySize l)')))
        self.pair('OvenPage', 'oxPage', 'OxFetch',
                  'four no yes', 'four yes yes',
                  ('(sySize : SiImage -> Nat) (Lt : Nat -> Nat -> Prop) (gePC : Nat) '
                   '(OwVisit : Nat -> (OpUse -> Nat) -> Nat -> Bit -> Bit -> Prop) (opWalk : Nat -> '
                   'SpMap -> Nat -> OpUse -> Nat) (add : Nat -> Nat -> Nat) (four three : Nat) (no yes '
                   ': Bit)',
                   'forall (j : Nat), Lt j (sySize l) -> let p := add gePC j; OwVisit p (opWalk r m p) '
                   'four no yes'),
                  more=(('four no yes', 'four no no'), ('four no yes', 'three no yes'), ('opWalk r m p', 'opWalk r m j')))
        self.pair('OvenCut', 'oxCut', 'OiAt',
                  'four no yes', 'four yes yes',
                  ('(GdLoaded : Nat -> SiImage -> SpConfig -> Prop) (seLink : Nat -> SeImage -> '
                   'SiImage) (gePC rzCode rzRo : Nat) (OcReady : GxPublic Nat -> SpConfig -> Prop) '
                   '(OwLayout : Nat -> SpMap -> Prop) (OiResume : DdFetch -> SeImage -> LrActions -> '
                   'SpConfig -> Prop) (gaRam : SpConfig -> SpMap) (ocRoot : GxPublic Nat -> SpConfig '
                   '-> Nat) (msRoot : GxPublic Nat) '
                   '(OwVisit : Nat -> (OpUse -> Nat) -> Nat -> Bit -> Bit -> Prop) (opWalk : Nat -> '
                   'SpMap -> Nat -> OpUse -> Nat) (And : Prop -> Prop -> Prop) (Le Lt : Nat -> Nat -> '
                   'Prop) (no yes : Bit)',
                   'let r := ocRoot msRoot x; let m := gaRam x; And (GdLoaded gePC (seLink gePC i) x) '
                   '(And (OcReady msRoot x) (And (OwLayout r m) (And (forall (j : Nat), Le rzCode j -> '
                   'Lt j rzRo -> OwVisit j (opWalk r m j) four no yes) (OiResume d i plan x))))'),
                  more=(('Lt j rzRo', 'Le j rzRo'),))
        self.pair('OvenAll', 'oxEach', 'OaEvery',
                  'Le k j', 'Lt k j',
                  ('(MkFree : DdFetch -> SeImage -> SpStep -> SpStep -> SpStep -> GvProbe -> LoView '
                   '-> GxPublic Nat -> SpConfig -> Nat -> Prop) (OaStep : LoView -> GxPublic Nat -> '
                   'GvProbe -> SpStep -> SpConfig -> Prop) (gvAfter : SpStep -> SpConfig -> Nat -> '
                   'SpConfig) '
                   '(Le Lt : Nat -> Nat -> Prop)',
                   'forall (k : Nat), Le k j -> And (MkFree d i s t bill a v root c k) (OaStep v root a '
                   't (gvAfter t c k))'),
                  more=(('gvAfter t c k', 'gvAfter s c k'),))
        self.pair('OvenProof', 'oxText', 'OxText',
                  'oxRead r m', 'oxRead gePC m',
                  ('(OxFetch : SiImage -> Nat -> SpMap -> Prop) (gaRam : SpConfig -> SpMap) '
                   '(GbFetch : Nat -> SiImage -> SpMap -> Prop) (oxRead : Nat -> SpMap -> SpMap) (gePC '
                   ': Nat)',
                   'let m := gaRam x; And (OxFetch l r m) (GbFetch gePC l (oxRead r m))'),
                  more=(('GbFetch gePC', 'GbFetch r'),))
        self.pair('OvenProof', 'oxAfter', 'OxAfter',
                  'Le k j', 'Lt k j',
                  ('(OaReport : DdFetch -> SeImage -> SpStep -> SpStep -> SpStep -> GvProbe -> LoView '
                   '-> GxPublic Nat -> SpConfig -> Nat -> Nat -> Prop) (ocRoot : GxPublic Nat -> '
                   'SpConfig -> Nat) (obRoot gePC : Nat) (mdGate : LoView -> GxPublic Nat -> '
                   'SxPermit) (mdRun : DdFetch -> SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig '
                   '-> Bit) -> GxInterrupt -> SpStep) (mdLedger : SiImage -> LrActions -> SxPermit -> '
                   'GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep) (mdAsk : '
                   'DdFetch -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
                   'GvProbe) (ocTest : LoView -> GxPublic Nat -> GvProbe -> SpStep -> SpConfig -> '
                   'Bit) (seLink : Nat -> SeImage -> SiImage) '
                   '(Le Lt : Nat -> Nat -> Prop) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
                   '(OxText : SiImage -> Nat -> SpConfig -> Prop) (vsScan : SpStep -> (SpConfig -> Bit) '
                   '-> Nat -> SpConfig -> Nat)',
                   'forall (v : LoView) (root : GxPublic Nat), Eq Nat (ocRoot root x) obRoot -> forall '
                   '(dev : GxDevice) (en : GxPublic Bit) (send : GxInterrupt) (n : Nat), let irq := '
                   'gxPublic Bit en; let p := mdGate v root; let s := mdRun d p root dev irq send; let '
                   't := mdRun d gvAll root dev irq send; let l := seLink gePC i; let bill := mdLedger '
                   'l plan p root dev irq send; let a := mdAsk d root dev irq send; let j := vsScan t '
                   '(ocTest v root a t) n x; And (OaReport d i s t bill a v root x n j) (forall (k : '
                   'Nat), Le k j -> let y := gvAfter t x k; OxText l (ocRoot root y) y)'),
                  more=(('gvAfter t x k', 'gvAfter t x j'),))
        self.pair('OvenProof', 'oxProof', 'OxProof',
                  'ocRoot msRoot x', 'obRoot',
                  ('(OiAt OxAfter : DdFetch -> SeImage -> LrActions -> SpConfig -> Prop) (seLink : '
                   'Nat -> SeImage -> SiImage) (gePC : Nat) (msRoot : GxPublic Nat) '
                   '(OxText : SiImage -> Nat -> SpConfig -> Prop) (ocRoot : GxPublic Nat -> SpConfig -> '
                   'Nat) (obRoot : Nat)',
                   'forall (x : SpConfig), OiAt d i plan x -> And (OxText (seLink gePC i) (ocRoot '
                   'msRoot x) x) (OxAfter d i plan x)'))

        # The RAM projection is checked directly at the first bridge in oxBytes.
        self.pair('OvenBytes', 'oxBytes', 'sfRam', '=> m)', '=> r)',
                  more=(('=> m)', '=> w)'),), reject='micRam')

    def test_cache_footprint_controls(self):
        self.pair('PalmProof', 'paPart', 'theorem paPart', 'pay i hi', 'pay a hi')

        # Concrete mismatches unfold the range recursion or page walk to
        # exhaustion. Check the specialized body in its real consumer first,
        # then distinguish the operands with symbolic operations at yqWire.
        base = self.work / 'PalmBase.form'
        text = base.read_text()
        for kind in ('Bit', 'Prop'):
            text = text.replace(f': GvAsk -> {kind} :=', f': (GvAsk -> {kind}) :=')
        base.write_text(text)
        widths = '(meRead meWrite : MeTag -> Nat -> Nat)'
        for proof, owner, params, expected, sites in (
            ('paHas', 'paTouch', widths + ' (paRange : Nat -> Nat -> Nat -> Bit) (orB : Bit -> Bit -> Bit)',
             'gvRec (fun (q : GvAsk) => Bit) no (fun (t : MeTag) (a d k : Nat) => '
             'orB (paRange a p (meRead t k)) (paRange d p (meWrite t k)))', (
                ('paRange a p', 'paRange d p'), ('paRange d p', 'paRange a p'),
                ('meRead t k', 'meWrite t k'), ('meWrite t k', 'meRead t k'),
                ('paRange a p', 'paRange a d'), ('paRange d p', 'paRange d a'))),
            ('paExact', 'PaHas', widths + ' (PaOne : Nat -> Nat -> Nat -> Prop) (Or : Prop -> Prop -> Prop)',
             'gvRec (fun (q : GvAsk) => Prop) Falsity (fun (t : MeTag) (a d k : Nat) => '
             'Or (PaOne a (meRead t k) p) (PaOne d (meWrite t k) p))', (
                ('PaOne a', 'PaOne d'), ('PaOne d', 'PaOne a'),
                ('meRead t k', 'meRead t a'), ('meWrite t k', 'meWrite t d'))),
            ('paPresent', 'PaPresent',
             '(PaResident : LoView -> Nat -> SpMap -> Nat -> Prop) '
             '(PaSlot : Bit -> Nat -> SpMap -> Nat -> Prop) (PaBase : Nat -> Prop) (And : Prop -> Prop -> Prop)',
             'And (PaResident v r m p) (And (PaBase p) (PaSlot no r m p))', (
                ('PaSlot no', 'PaSlot yes'), ('PaBase p', 'PaBase r'), ('no r m p', 'no p m r'))),
            ('paIn', 'paWord', '(maMemory : SpMap -> SpMap) (gmRead : SpMap -> AvMem) (awNoCreate : Nat -> AvMem -> Nat -> Nat)',
             'gmRead (maMemory m) (awNoCreate r (gmRead (maMemory m)) p) zero', (
                ('r f p', 'p f r'), ('f p) zero', 'f p) p'), ('r f p', 'r f r'))),
            ('paSome', 'paKey', '(adRegion : Nat -> Bit) (aiBase : Nat -> Nat) '
             '(beq : Nat -> Nat -> Bit) (andB : Bit -> Bit -> Bit)',
             'andB (adRegion j) (beq (aiBase j) p)', (
                ('aiBase j', 'j'), ('adRegion j', 'adRegion p'))),
            ('paRead', 'ayFlag', '(sbxLow : Nat -> Bit) (sbxHalf : Nat -> Nat) (andB : Bit -> Bit -> Bit)',
             'andB (sbxLow x) (andB (sbxLow (sbxHalf (sbxHalf x))) (pick Bit w (sbxLow (sbxHalf x)) yes))', (
                ('sbxHalf (sbxHalf x)', 'sbxHalf x'), ('pick Bit w', 'pick Bit no'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('PalmProof', proof, owner, *sites[0], factory=(params, expected), more=sites[1:])

    def test_cache_operands(self):
        # Direct mismatches unfold the entire walk. Use the original RHS as
        # the wiring reference and recheck its specialization in each closure.
        def wire(module, owner, params):
            path = self.work / (module + '.form')
            source = path.read_text()
            [decl] = [d for d in re.split(r'(?m)(?=^def )', source)
                      if d.startswith('def ' + owner + ' ')]
            head, body = decl.split(':=', 1)
            if '->' in head:
                prefix, result = head.rsplit(' : ', 1)
                path.write_text(source.replace(head, f'{prefix} : ({result.strip()}) '))
            return params, body.strip()

        guard = wire('PondBase', 'pbTest',
                     '(pbCheck : Nat -> SpMap -> SpMap -> Bit -> LoView) '
                     '(lguardSpan : LoView -> Nat -> Nat -> Bit) '
                     '(meRead meWrite : MeTag -> Nat -> Nat)')
        # Exercise both directions of the guard and the failing operand witness.
        for proof, site, changes in (
            ('pbClean', 'no) a (meRead t k)', ('yes) a (meRead t k)', 'no) d (meRead t k)',
                                               'no) a (meWrite t k)')),
            ('pbExact', 'yes) d (meWrite t k)', ('no) d (meWrite t k)', 'yes) a (meWrite t k)',
                                                 'yes) d (meRead t k)')),
            ('pbFailure', 'pbCheck r m u no', ('pbCheck r m m no', 'pbCheck r u m no')),
        ):
            with self.subTest(proof=proof):
                self.pair('PondProof', proof, 'pbTest', site, changes[0], guard,
                          more=tuple((site, change) for change in changes[1:]))

        self.pair('PondRead', 'pbLoad', 'pbRead', 'm (pbLoc u a)', 'm a',
                  wire('PondBase', 'pbRead', '(pbLoc : SpMap -> SpMap)'), more=(
            ('m (pbLoc u a)', 'u (pbLoc m a)'),
            ('m (pbLoc u a)', 'm (pbLoc m a)'),
            ('m (pbLoc u a)', 'm (pbLoc u (succ a))'),
        ))
        # Destination is physical, returned data is indexed by virtual address.
        self.pair('PondWrite', 'pbWrite', 'mbScatter', '(loc j) (out j)', 'j (out (loc j))',
                  wire('MeshBase', 'mbScatter', '(upd : SpMap -> Nat -> Nat -> SpMap)'), more=(
            ('(loc j) (out j)', '(loc j) (out (loc j))'),
            ('add a i', 'add a (succ i)'),
            ('upd prior', 'upd m'),
        ))
        self.pair('PondMiss', 'pbSome', 'lguardSpan', 'add a n', 'add a (succ n)',
                  more=(('andB r (v (add a n))', 'r'),))
        self.pair('PondProof', 'pbBad', 'PbBad', 'paWord r m p', 'paWord r u p',
                  wire('PondBase', 'PbBad', '(paWord : Nat -> SpMap -> Nat -> Nat) '
                       '(adRegion : Nat -> Bit) (aiBase : Nat -> Nat) (And : Prop -> Prop -> Prop) '
                       '(MaGrant : LoView -> Nat -> SpMap -> Bit -> Nat -> Prop) '
                       '(PaSlot : Bit -> Nat -> SpMap -> Nat -> Prop) '
                       '(PbFault : Nat -> SpMap -> SpMap -> Bit -> Nat -> Prop)'), more=(
            ('paWord r m p', 'paWord r m j'),
            ('Eq Nat (u p) f', 'Eq Nat (m p) f'),
            ('Eq Nat (u p) f', 'Eq Nat (u j) f'),
        ))

    def test_cache_retention_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for proof, owner, sites in (
            ('peEmpty', 'peHot', (('=> no', '=> yes'),)),
            ('peEmpty', 'peBits', (('=> zero', '=> p'),)),
            ('peBorn', 'peHot', (
                ('keep n p', 'ask n p'), ('ask n p', 'ask p n'),
                ('orB', 'andB'))),
            ('peBorn', 'peBits', (
                ('word n p', 'word p n'), ('ask n p', 'keep n p'),
                ('peHot ask keep n p', 'peHot ask keep p n'))),
            ('peHotRead', 'peBits', (('prior p', 'word n p'),)),
            ('peGone', 'peBits', (('zero)) zero', 'zero)) (prior p)'),)),
            ('peGone', 'peHot', (('andB', 'orB'),)),
            ('peCold', 'peRead', (
                ('(word k p)', '(word p k)'),)),
            ('peBorn', 'peMiss', (
                ('ask k p', 'keep k p'), ('notB (peHot ask keep k p)', 'peHot ask keep k p'))),
            ('peClear', 'peKeep', (
                ('kill k p', 'drop k p'), ('drop k p', 'kill k p'))),
            ('peOnce', 'PeKept', (('keep k p', 'keep p k'),)),
            ('peFrom', 'PeFrom', (('word j p', 'word n p'),)),
            ('peHit', 'PeFill', (
                ('ask keep j p', 'ask keep n p'), ('keep p j n', 'keep p (succ j) n'))),
            ('peBest', 'PeBase', (('peCost ask keep', 'peCost ask full'),)),
            ('pePrice', 'peCost', (
                ('peMiss ask keep n p', 'ask n p'), ('(succ c) c', 'c (succ c)'),
                ('n p) (succ c)', 'p n) (succ c)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('PineProof', proof, owner, *sites[0], more=sites[1:])

    def test_cache_retirement(self):
        for module, proof, owner, edits in (
            ('PivotClean', 'pvOut', 'pvKill', (
                ('andB', 'orB'), ('pvArg c', 'pvPC c'))),
            ('PivotClean', 'pvIn', 'pvKill', (
                ('pvPC c', 'pvArg c'), (' p)', ' zero)'))),
            ('PivotDone', 'pvDone', 'pvRetired', (
                ('notB irq', 'irq'), ('gaBad e', 'gaBad c'),
                ('succ (pvPC c)', 'pvPC c'))),
            ('PivotPage', 'pvSame', 'pvArg', (('r four', 'r zero'),)),
            ('PivotPage', 'pvAll', 'pvSite', (('beq pc jqPc', 'beq pc rdInv'),)),
            ('PivotMatch', 'pvAt', 'pvSite', (
                ('aiBase arg', 'arg'), ('andB', 'orB'))),
            ('PivotRaw', 'pvrMove', 'pvMove', (
                ('me_K', 'me_t'), ('spEdge no', 'spEdge yes'),
                ('succ pc', 'pc'), ('bytes zero', 'l zero'))),
            ('PivotProof', 'pvLaw', 'pvLocal', (('r four', 'r zero'),)),
            ('PivotProof', 'pvLaw', 'pvWhole', (('yes', 'no'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                reject = {'pvSame': 'pvpSite', 'pvAll': 'pvpFull'}.get(proof)
                self.pair(module, proof, owner, *edits[0], more=edits[1:], reject=reject)

        # Keep the loaded-site proofs, but distinguish operands before the
        # concrete device dispatch and execution history can normalize.
        self.pair('PivotPort', 'pvWrite', 'jqWorld', 'r four', 'w four',
                  ('(upd : SpMap -> Nat -> Nat -> SpMap)', 'upd w four (r four)'))
        for owner, op, modrm, wrong in (
            ('diBytes', 'ib01', 'ib3f', 'ibdf'),
            ('jqBytes', 'ib22', 'ibdf', 'ib3f'),
        ):
            with self.subTest(owner=owner):
                self.pair('PivotProof', 'pvSites', owner, modrm, wrong,
                          ('(cons : Nat -> NList -> NList)', f'cons ib0f (cons {op} (cons {modrm} nil))'))
        self.pair('PivotProof', 'pvVisit', 'ptKill', '(t x)', '(t c)',
                  ('(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (pvKill : SpConfig -> SpTick -> LoView)',
                   'fun (k : Nat) => let x := gvAfter t c k; pvKill x (t x)'),
                  more=(('pvKill x', 'pvKill c'),))

    def test_cache_origin_controls(self):
        for module, proof, owner, sites in (
            ('Clean', 'ptClear', 'PtQuiet', (
                ('ask k p', 'ask i p'), ('Lt k n', 'Lt i n'),
                ('word i p', 'word i k'))),
            ('Drop', 'ptEvery', 'theorem ptEvery', (
                ('=> yes)) word', '=> no)) word'), ('kept i', 'kept k'))),
            ('Policy', 'ptPolicy', 'theorem ptPolicy', (
                ('kill z p) no) ->', 'kill i p) no) ->'),
                ('Lt i k ->', 'Lt i n ->'), ('ask k p) ->', 'ask i p) ->'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Portage' + module, proof, owner, *sites[0], more=sites[1:])

    def test_cache_origin_operands(self):
        # Direct mismatches here unfold the execution or page walk to exhaustion.
        # Factor one operand in place, retaining its consumer in the checked cut.
        for file, module, proof, prefix, sites in (
            ('PortageBase', 'Origin', 'ptBorn', 'def PtOrigin', (
                ('PeFill ask keep p @ k', 'i k', 'i', 'k'),
                ('drop @ p', 'z i', 'z', 'i'),
                ('ptWord t root c @ p', 'i k', 'i', 'k'))),
            ('PortageBase', 'Origin', 'ptBorn', 'def ptWord', (
                ('gvAfter t c @', 'k', 'k', 'succ k'),)),
            ('PalmBase', 'Origin', 'ptBorn', 'def paWord', (
                ('awNoCreate r f @', 'p r', 'p', 'r'),
                ('awNoCreate @ f p', 'r p', 'r', 'p'))),
            ('PortageBase', 'Loss', 'ptLost', 'def PtLost', (
                ('bad @ b', '', 'no', 'yes'), ('bad yes @', 'd b', 'd', 'b'),
                ('add b @', 'j n', 'j', 'n'))),
            ('PortageBase', 'Loss', 'ptOld', 'def PtOld', (
                ('drop p @ k', 'i k', 'i', 'k'), ('root c @ p)', 'k i', 'k', 'i'))),
            ('PortageStable', 'Stable', 'ptStable', 'theorem ptStable', (
                ('no @ n', 'a d', 'a', 'd'), ('yes d @', 'e n', 'e', 'n'),
                ('paTouch @ q', 'p r', 'p', 'r'))),
        ):
            path = self.work / (file + '.form')
            source = path.read_text()
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(owner=prefix, context=context):
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    params = f' ({args} : Nat)' if args else ''
                    kind = 'Nat' if args else 'Bit'
                    helper = f'def ptcArg{params} : {kind} := {old}\n\n'
                    call = f'(ptcArg {args})' if args else 'ptcArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair('Portage' + module, proof, 'ptcArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_cache_audit_controls(self):
        self.pair('PulseData', 'plBack', 'PlReady', 'Lt k n', 'Lt n k')
        # Keep the real consumer in each closure. Abstract the deep machine
        # predicates only where comparing different ticks exhausts reduction.
        ready = 'SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Prop'
        wires = {
            'PlReady': (f'(PlUse : {ready})',
                        'forall (k : Nat), Lt k n -> PlUse t a root c drop k'),
            'PlCoherent': (
                f'(ptAsk : SpStep -> GvProbe -> SpConfig -> PeLog) (ptKill : SpStep -> SpConfig -> PeLog) '
                '(ptWord : SpStep -> GxPublic Nat -> SpConfig -> PeRam) '
                '(PtQuiet : PeLog -> PeLog -> PeRam -> Nat -> Prop) '
                f'(PlReady : {ready}) (PlPolicy : PeLog -> PeLog -> PeRam -> Nat -> Prop)',
                'let ask := ptAsk t a c; let kill := ptKill t c; let word := ptWord t root c; '
                'let good := PlReady t a root c drop n; And (PlReady t a root c pnFull n) '
                '(And (PtQuiet ask (peKeep kill drop) word n -> good) (PlPolicy ask kill word n -> good))'),
            'PlAudit': (
                f'(PlReady : {ready}) (PlExact : LoView -> Nat -> Nat -> Prop) '
                '(ptTest : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> LoView) '
                '(PtLost : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Prop)',
                'let b := ptTest t a root c drop; let good := PlReady t a root c drop; '
                'And (PlExact b n i) (And (good i) (And (Eq Nat i n -> good n) '
                '(And (good n -> Eq Nat i n) (Lt i n -> PtLost t a v root c drop i))))'),
        }
        for module, proof, owner, sites in (
            ('First', 'plFirstLaw', 'plFirst', (
                ('Nat) zero', 'Nat) (succ zero)'), ('beq i n', 'beq i i'),
                ('b n', 'b (succ n)'), ('(succ n) n', 'n (succ n)'),
                ('n) i)', 'n) n)'))),
            ('Stick', 'plFinish', 'PlExact', (
                ('PlFirst b n i', 'PlFirst b n n'),
                ('PlAll b n ->', 'PlAll b i ->'),
                ('Lt i k', 'Lt n k'), ('plFirst b k) i', 'plFirst b k) k'))),
            ('Data', 'plReady', 'PlReady', (
                ('Lt k n', 'Le k n'), ('drop k', 'drop n'))),
            ('Data', 'plBack', 'PlReady', (
                ('drop k', 'drop (succ k)'),)),
            ('Meter', 'plLog', 'PlLog', (
                ('peHot ask', 'peHot kill'), ('peMiss ask', 'peMiss drop'),
                ('peCost ask keep p', 'peCost ask keep n'),
                ('succ (cost n)', 'cost n'), ('n)) (cost n)', 'n)) (succ (cost n))'),
                ('drop n p', 'drop p n'))),
            ('Audit', 'plCoherent', 'PlCoherent', (
                ('PlPolicy ask', 'PlPolicy kill'), ('pnFull n', 'drop n'))),
            ('Audit', 'plAudit', 'PlAudit', (
                ('And (good i)', 'And (good n)'), ('good n ->', 'good i ->'),
                ('drop i', 'drop n'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Pulse' + module, proof, owner, *sites[0], more=sites[1:],
                          factory=wires.get(owner))

    def test_cache_charge(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('PennyBalance', 'pnBalance', 'pnSeen', 'p n', 'n p',
                  more=(('p n', '(succ p) n'),), reject='pnJoin')
        self.pair('PennyCold', 'pnAll', 'pnFull', '=> yes', '=> no', reject='pncCold')
        # Keep the real proof at its concrete operations, but distinguish wiring
        # symbolically before conversion can unfold the entire page aperture.
        price = ('(pnCount : LoView -> Nat -> Nat) (peMiss : PeLog -> PeLog -> PeLog) (asTop : Nat)',
                 'fun (k : Nat) => pnCount (peMiss ask keep k) asTop')
        for module, proof, owner, factory, sites in (
            ('Best', 'pnBest', 'pnPrice', price, (
                ('keep k', 'keep (succ k)'), ('ask keep k', 'keep ask k'))),
            ('Worst', 'pnWorst', 'pnPrice', price, (
                ('ask keep k', 'ask ask k'), ('asTop', '(succ asTop)'))),
            ('Data', 'pnData', 'pnSpan', (
                '(paRange : Nat -> Nat -> Nat -> Bit)', 'fun (p : Nat) => paRange a p n'), (
                ('a p n', 'p a n'), ('a p n', 'a n p'))),
            ('Balance', 'pnBalance', 'pnUnit', (
                '(one zero : Nat)', 'pick Nat b one zero'), (
                ('one zero', 'zero one'), ('one zero', 'one one'))),
            ('Data', 'pnData', 'meRead', (
                '(add : Nat -> Nat -> Nat) (meDataRead mePop : MeTag -> Nat -> Nat)',
                'add (meDataRead t k) (mePop t k)'), (
                ('meDataRead t k', 'meDataRead t zero'), ('mePop t k', 'mePop t zero'),
                ('mePop', 'meDataRead'))),
            ('Where', 'pnLive', 'PaOne', (
                '(add : Nat -> Nat -> Nat) (aiBase : Nat -> Nat) (adRegion : Nat -> Bit)',
                'forall (G : Prop), (forall (i : Nat), Lt i n -> Holds (adRegion (add a i)) -> '
                'Eq Nat (aiBase (add a i)) p -> G) -> G'), (
                ('adRegion (add a i)', 'adRegion a'), ('aiBase (add a i)', 'aiBase a'))),
            ('Proof', 'pnPaid', 'PnMiss', (
                '(peKeep : PeLog -> PeLog -> PeLog) (peNone pnFull : PeLog) '
                '(pnBill : PeLog -> PeLog -> Nat -> Nat) (pnSeen : PeLog -> PeLog -> Nat -> SpMap) '
                '(pnSum : SpMap -> Nat -> Nat) (asTop : Nat)',
                'let keep := peKeep kill drop; let bill := pnBill ask keep n; '
                'And (Eq Nat bill (pnSum (pnSeen ask keep n) asTop)) '
                '(And (Le (pnBill ask (peKeep kill peNone) n) bill) '
                '(Le bill (pnBill ask (peKeep kill pnFull) n)))'), (
                ('kill peNone', 'drop peNone'), ('kill pnFull', 'kill peNone'),
                ('pnSeen ask keep n', 'pnSeen ask keep (succ n)'), ('keep n;', 'keep zero;'))),
            ('Proof', 'pnMeasure', 'pnTraffic', (
                '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (pnBytes : GvAsk -> Nat)',
                'fun (k : Nat) => pnBytes (a (gvAfter t c k))'), (
                ('t c k', 't c (succ k)'), ('t c k', 't c zero'))),
        ):
            with self.subTest(owner=owner, proof=proof):
                self.pair('Penny' + module, proof, owner, *sites[0], factory, more=sites[1:])

    def test_cache_transfer_controls(self):
        for module, proof, owner, sites in (
            ('On', 'pxOrd', 'pxAction', (
                ('ip (succ pc)', 'ip pc'),
                ('sxResume ip stack t word', 'sxResume ip stack t j'),
                ('body x k', 'body k x'),
                ('k dest take', 'k pc take'),
                ('(notB trap)', 'trap'))),
            ('On', 'pxOrd', 'pxOn', (
                ('loc x r', 'loc k r'),
                ('world x k', 'world k x'),
                ('ip c pc stack', 'ip c x stack'))),
            ('Device', 'pxDevice', 'pxRaw', (
                ('device pc stack', 'device zero stack'),
                ('stack r w', 'stack w r'),
                ('r w t a', 'r w t nil'))),
            ('Deliver', 'pxIrq', 'pxEnv', (
                ('gxDeliver t a ret', 'gxDeliver t ret a'),
                ('t a ret (pxUse', 't a stack (pxUse'),
                ('send pc stack', 'send (succ pc) stack'),
                ('stack r w', 'stack w r'))),
            ('Proof', 'pxSite', 'pxEval', (
                ('code pc', 'code (succ pc)'),
                ('stack s x k', 'stack s k x'),
                ('pc stack s', 'pc a s'))),
            ('Proof', 'pxTick', 'pxLinked', (
                ('siIp b l', 'siIp zero l'),
                ('irq (pxEnv', '(fun (c : SpConfig) => no) (pxEnv'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Pixel' + module, proof, owner, *sites[0], more=sites[1:])

        # Expanding a mismatched image through pxPack exhausts conversion.
        # Compare the wiring symbolically, checking both real specializations.
        factory = (
            '(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
            '(gvPass : SxPermit -> SpConfig -> GvAsk -> Bit) (pxGate : SpMap -> SxPermit) '
            '(pbRead : SpMap -> SpMap -> SpMap) (mdLock : SxPermit -> SpConfig -> SxPermit) '
            '(gePC : Nat) (mdInput : Nat -> SpConfig -> SpConfig) '
            '(pxPack : SpMap -> SpMap -> GvAsk -> Bit -> SpTick -> SpTick) '
            '(pxLinked : SpMap -> Nat -> SiImage -> SxPermit -> GxDevice -> '
            '(SpConfig -> Bit) -> GxInterrupt -> SpStep)',
            'fun (c : SpConfig) => let m := gaRam c; let x := mdInput (gxPublic Nat root c) c; '
            'let q := vsProbe d gePC dev irq send x; let p := pxGate u; '
            'pxPack u m q (gvPass p c q) '
            '(pxLinked (pbRead u m) gePC (d gePC x) (mdLock p c) dev irq send x)')
        self.pair('PixelProof', 'pxEqual', 'pxRun', 'd gePC x', 'd gePC c', factory)
        self.pair('PixelProof', 'pxIssue', 'pxRun', 'dev irq send x)', 'dev irq send c)', factory)

    def test_cache_scatter_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct mismatches below unfold the page walk beyond the checker budget.
        # Group arrow results only for the symbolic Eq witness.
        factory = self.quay_factory

        def wire(owner, line, params, expected):
            line = re.sub(r' : (\w+ -> \w+) :=', r' : (\1) :=', line, count=1)
            return factory(owner, line, params, expected)

        self.quay_factory = wire
        self.addCleanup(delattr, self, 'quay_factory')
        wires = {
            'pxGate': ('(lguardSpan : (Nat -> Bit) -> Nat -> Nat -> Bit) (pbBit : SpMap -> Bit -> Nat -> Bit)',
                       'fun (c : SpConfig) (w : Bit) => lguardSpan (pbBit u w)'),
            'PxRead': ('(srLoad : SpMap -> Nat -> Nat -> Nat)',
                       'gvRec (fun (q : GvAsk) => Prop) (Eq Bit yes yes) (fun (t : MeTag) (a b k : Nat) => '
                       'Eq Nat (srLoad bus a (meRead t k)) (srLoad m a (meRead t k)))'),
            'pxWrite': ('(mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> SpMap) (pbLoc : SpMap -> SpMap)',
                        'gvRec (fun (q : GvAsk) => SpMap) m (fun (tag : MeTag) (src dst k : Nat) => '
                        'mbScatter (pbLoc u) m out dst (meWrite tag k))'),
            'pxOut': ('(pxWrite : SpMap -> SpMap -> SpMap -> GvAsk -> SpMap) (mdPut : SpMap -> SpConfig -> SpConfig)',
                      'mdPut (pick SpMap pass (pxWrite u m (gaRam d) q) m) d'),
            'pxPack': ('(pxOut : SpMap -> SpMap -> GvAsk -> Bit -> SpConfig -> SpConfig)',
                       'spTickRec (fun (x : SpTick) => SpTick) spIdle (fun (b : Bit) (t : MeTag) (a : NList) '
                       '(k : Nat) (d : SpConfig) => spEdge b t a k (pxOut u m q pass d))'),
        }
        for module, proof, owner, sites in (
            ('PixelPermit', 'pxAllow', 'pxGate', (
                ('pbBit u w', 'pbBit u no'), ('pbBit u w', 'pbBit u yes'))),
            ('PixelOp', 'pxUseEq', 'pxUse', (
                ('src dst k)', 'dst src k)'),
                ('gxCommit m', 'gxCommit bus'), ('t dst k', 't src k'),
                ('srLoad bus', 'srLoad m'), ('bus src', 'bus dst'),
                ('meRead t k', 'meWrite t k'), ('spstate r m w', 'spstate r bus w'))),
            ('PixelDevice', 'pxDevice', 'pxRaw', (
                ('pxUse bus', 'pxUse m'), ('c r m w', 'c r w m'),
                ('stack r w', 'stack r m'), ('w t a', 'w t stack'))),
            ('PixelRead', 'pxRead', 'PxRead', (
                ('bus a', 'bus b'), ('m a', 'm b'))),
            ('PixelStore', 'pxsWrite', 'pxWrite', (
                ('SpMap) m', 'SpMap) out'), ('pbLoc u', 'pbLoc m'),
                ('m out dst', 'out m dst'), ('out dst', 'out src'),
                ('meWrite tag', 'meRead tag'))),
            ('PixelStore', 'pxStore', 'pxOut', (
                ('pxWrite u m', 'pxWrite m u'), ('q) m', 'q) (gaRam d)'))),
            ('PixelStore', 'pxStore', 'pxPack', (
                ('q pass d', 'q b d'), ('spEdge b', 'spEdge pass'))),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, *sites[0], more=sites[1:], factory=wires.get(owner))

    def test_cache_execution(self):
        self.pair('PrismAppend', 'prAppendEq', 'prAppend', 'spEnd y', 'spEnd x',
                  more=(('spMore x', 'spMore y'), ('a k (spEnd', 'a zero (spEnd')))
        self.pair('PrismNext', 'prNext', 'prSelect', 'data p', 'now p',
                  more=(('now p', 'data p'),),
                  factory=('',
                           'fun (p : Nat) => pick Nat (hot p) (data p) (now p)'))
        # Direct mismatches expand the whole machine. As in keystone timing,
        # factor one operand inside the actual declaration before cutting.
        for module, proof, owner, context, kind, inputs, changes in (
            ('Law', 'prLaw', 'prRun', 'drop @ A', 'Nat', 'k', ('zero', 'succ k')),
            ('Proof', 'prMore', 'prCycle', 'drop @ p', 'Nat', 'k p', ('p', 'succ k')),
            ('Proof', 'prMore', 'prCycle', 'prHot ask @ hot', 'LoView', 'keep ask hot', ('ask', 'hot')),
            ('Proof', 'prMore', 'prCycle', 'prData @ keep', 'LoView', 'ask keep hot', ('keep', 'hot')),
            ('Proof', 'prMore', 'prCycle', 'prMiss ask @', 'LoView', 'hot keep ask', ('keep', 'ask')),
            ('Proof', 'prMore', 'prDo', 'drop @ A', 'Nat', 'k bill', ('bill',)),
            ('Proof', 'prReceipt', 'prPrice', '=> @', 'Nat', 'cost', ('zero',)),
            ('Proof', 'prReceipt', 'prIssue', 'prSelect hot @', 'SpMap', 'data',
             ('fun (p : Nat) => zero',)),
            ('Proof', 'prReceipt', 'prHistoryOf', '=> @', 'SpHistory', 'h', ('spEnd (shFinal h)',)),
            ('Every', 'prLive', 'prCPU', 'pxRun @ d', 'SpMap', 'u', ('fun (p : Nat) => zero',)),
            ('Proof', 'prMachine', 'prCPU', 'pxRun @ d', 'SpMap', 'u', ('fun (p : Nat) => u (succ p)',)),
        ):
            with self.subTest(owner=owner, context=context):
                path = self.work / ('PrismProof.form' if owner in (
                    'prPrice', 'prIssue', 'prHistoryOf') else 'PrismBase.form')
                source = path.read_text()
                [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                          if d.startswith(f'def {owner} ')]
                arg = inputs.split()[0]
                site = context.replace('@', arg)
                self.assertEqual(decl.count(site), 1)
                helper = f'def prcArg ({inputs} : {kind}) : {kind} := {arg}\n\n'
                wired = decl.replace(site, context.replace('@', f'(prcArg {inputs})'))
                path.write_text(source.replace(decl, helper + wired))
                try:
                    sites = [(':= ' + arg, ':= ' + new) for new in changes]
                    self.pair('Prism' + module, proof, 'prcArg', *sites[0],
                              more=sites[1:], factory=('', arg))
                finally:
                    path.write_text(source)

    def test_cache_provenance(self):
        (self.work / 'ElfPayload.form').touch()
        # Abstract expensive walk and RAM operations only where a direct
        # mismatch exhausts normalization. pair also checks the concrete proof.
        wires = {
            'PwSite': (
                '(maMemory : SpMap -> SpMap) (gmRead : SpMap -> AvMem) (awNoCreate : Nat -> AvMem -> Nat -> Nat) (PwPath : (W64 '
                '-> Nat) -> AvMem -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop) (awFrame : (W64 -> Nat) '
                '-> Nat -> Nat) (alLit : W64 -> Nat)',
                'let x := gmRead (maMemory m); Or (Eq Nat (awNoCreate r x p) b) (PwPath alLit x p b '
                'four (awFrame alLit r) (alLit 0x27))'),
            'PwField': (
                '(gmRead : SpMap -> AvMem) (maMemory : SpMap -> SpMap) (PwSite : Nat -> SpMap -> Nat '
                '-> Nat -> Prop)',
                'forall (G : Prop), (forall (b : Nat), PwSite r m p b -> (Eq Nat (gmRead (maMemory m) '
                'b zero) (gmRead (maMemory u) b zero) -> Falsity) -> G) -> G'),
            'PwByte': (
                '(PwSite : Nat -> SpMap -> Nat -> Nat -> Prop) (pwAt : Nat -> Nat -> Nat)',
                'forall (G : Prop), (forall (b i : Nat), PwSite r m p b -> Lt i eight -> (Eq Nat (u '
                '(pwAt b i)) (m (pwAt b i)) -> Falsity) -> G) -> G'),
            'PwStore': (
                '(MbFinal : SpMap -> Nat -> Nat -> Nat -> Prop) (maReal : Nat -> SpMap -> SpMap) '
                '(mnAfter : Nat -> SpMap -> Nat -> Nat -> Nat -> SpMap) (OcByte : LoView -> Nat -> '
                'SpMap -> Bit -> Nat -> Prop) (MnStore : Nat -> SpMap -> SpMap -> Nat -> Nat -> Nat '
                '-> Prop) (meWrite : MeTag -> Nat -> Nat) (add : Nat -> Nat -> Nat)',
                'forall (G : Prop), (forall (t : MeTag) (a d k x j : Nat), Eq GvAsk q (gvTry t a d k) '
                '-> MnStore r m u d (meWrite t k) x -> MbFinal (maReal r m) d (meWrite t k) j -> Eq '
                'Nat (maReal r m (add d j)) y -> Eq Nat (u y) (mnAfter r m d (meWrite t k) x (add d '
                'j)) -> OcByte v r m yes (add d j) -> G) -> G'),
            'PwIssues': (
                '(MnIssue : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Prop) (gvAfter '
                ': SpStep -> SpConfig -> Nat -> SpConfig)',
                'forall (k : Nat), Lt k n -> MnIssue t a v root (gvAfter t c k)'),
            'PwWindow': (
                '(PwRoots : SpStep -> GxPublic Nat -> SpConfig -> Nat -> Prop) (PtPassed PwIssues : '
                'SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Nat -> Prop)',
                'And (PwRoots t root c n) (And (PtPassed t a v root c n) (PwIssues t a v root c n))'),
            'PwCause': (
                '(pwAt : Nat -> Nat -> Nat) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (ocRoot : GxPublic Nat -> SpConfig '
                '-> Nat) (gaRam : SpConfig -> SpMap) (PwSite : Nat -> SpMap -> Nat -> Nat -> Prop) '
                '(PwLast : SpMap -> Nat -> Nat -> Nat -> Prop) (pwCell : SpStep -> SpConfig -> Nat -> '
                'SpMap) (PwStore : LoView -> Nat -> SpMap -> SpMap -> GvAsk -> Nat -> Prop)',
                'let start := gvAfter t c i; let r := ocRoot root start; let m := gaRam start; let u '
                ':= gaRam (gvAfter t c k); forall (G : Prop), (forall (b f j : Nat), let y := pwAt b '
                'f; let x := gvAfter t c j; PwSite r m p b -> Lt f eight -> (Eq Nat (u y) (m y) -> '
                'Falsity) -> PwLast (pwCell t c y) i k j -> PwStore v (ocRoot root x) (gaRam x) '
                '(gaRam (gvAfter t c (succ j))) (a x) y -> G) -> G'),
        }
        # Slice each producer independently so downstream consumers cannot
        # mask which link rejected the changed operand.
        for proof, owner, consumer, sites in (
            ('pwWalk', 'PwPath', 'pwwInd', (
                ('awAddr lit p a s', 'awAddr lit p a p'),
                ('x slot', 'x a'), ('lit 0x9', 'lit 0x8'))),
            ('pwField', 'PwSite', 'pwField', (
                ('awNoCreate r x p', 'awNoCreate r x r'),
                ('p b four', 'p b three'))),
            ('pwField', 'PwField', 'pwField', (
                ('maMemory u', 'maMemory m'),)),
            ('pwByte', 'PwByte', 'pwByte', (
                ('Lt i eight', 'Le i eight'), ('u (pwAt b i)', 'u (pwAt b zero)'))),
            ('pwLast', 'PwLast', 'pwlMake', (
                ('Le i j', 'Lt i j'), ('Lt j k', 'Le j k'),
                ('(f h) (f k)', '(f h) (f j)'))),
            ('pwStore', 'PwStore', 'pwsHit', (
                ('MbFinal (maReal r m)', 'MbFinal (maReal r u)'),
                ('maReal r m (add d j)', 'maReal r m d'),
                ('x (add d j)', 'x d'), ('yes (add d j)', 'yes d'))),
            ('pwIssue', 'PwIssues', 'pwIssue', (('Lt k n', 'Le k n'),)),
            ('pwRoots', 'PwRoots', 'pwRoots', (('Le k n', 'Lt k n'),)),
            ('pwSame', 'PwRoots', 'pwSame', (('gvAfter t c k', 'gvAfter t c n'),)),
            ('pwWindow', 'PwWindow', 'pwWindow', (
                ('PwIssues t a v root c n', 'PwIssues t a v root c zero'),)),
            ('pwChanged', 'pwCell', 'pwChanged', (('gvAfter t c j', 'gvAfter t c y'),)),
            ('pwCause', 'PwCause', 'pwCause', (
                ('Lt f eight', 'Le f eight'), ('i k j', 'i k i'),
                ('(succ j)', 'j'), ('(a x)', '(a start)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('PlumeProof', proof, owner, *sites[0], more=sites[1:],
                          factory=wires.get(owner), reject=None if owner in wires else consumer)

    def test_cache_diagnostics(self):
        base = self.work / 'PageantBase.form'
        base.write_text(base.read_text().replace(': PrObserve Bit :=', ': (PrObserve Bit) :='))
        # Direct mismatches unfold the concrete machine to checker exhaustion.
        # Check each specialization in its consumer before probing symbolic operands.
        wires = {
            'pgTest': (
                '(prRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> forall (A: Type), Nat -> '
                'PrObserve A -> A) (pgCheck : GvProbe -> GxPublic Nat -> PrObserve Bit)',
                'fun (k : Nat) => prRun step a root c drop Bit k (pgCheck a root)'),
            'pgCheck': (
                '(pbTest : Nat -> SpMap -> SpMap -> GvAsk -> Bit) (prSelect : LoView -> SpMap -> SpMap -> '
                'SpMap) (prWord : GxPublic Nat -> SpConfig -> SpMap) (ocRoot : GxPublic Nat -> SpConfig -> Nat)'
                ' (gaRam : SpConfig -> SpMap) (shFinal : SpHistory -> SpConfig)',
                'fun (h : SpHistory) (hot : LoView) (data : SpMap) (bill : Nat) => let x := shFinal h; let u :='
                ' prSelect hot data (prWord root x); pbTest (ocRoot root x) (gaRam x) u (a x)'),
            'PgReplay': (
                '(PrReceipt : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> '
                'Prop) (PlExact : LoView -> Nat -> Nat -> Prop) (pgTest : PrEngine -> GvProbe -> GxPublic Nat '
                '-> SpConfig -> PeLog -> LoView) (plFirst : LoView -> Nat -> Nat)',
                'let check := pgTest step a root c drop; let ok := PrReceipt step t a root c drop i; And ok '
                '(And (Eq Nat (plFirst check n) i) (PlExact check n i))'),
            'PgAnswer': (
                '(PlAudit : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Nat -> '
                'Prop) (PgLoss : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> '
                'Prop) (PgReplay : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat ->'
                ' Nat -> Prop) (PgOrigin : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> PeLog -> '
                'Nat -> Prop) (PgCost : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Prop) '
                '(PlCoherent : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> Nat -> PeLog -> Prop) (PgChoice'
                ' : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Prop)',
                'And (PlAudit t a v root c drop n i) (And (PgReplay step t a root c drop n i) (And (Lt i n -> '
                'PgLoss t a v root c drop i) (And (PgOrigin t a v root c drop n) (And (PgCost t a root c drop) '
                '(And (PlCoherent t a root c n drop) (PgChoice step t a root c drop n))))))'),
            'PgOrigin': (
                '(PeFill : PeLog -> PeLog -> Nat -> Nat -> Nat -> Prop) (ptWord : SpStep -> GxPublic Nat -> '
                'SpConfig -> PeRam) (ptAsk : SpStep -> GvProbe -> SpConfig -> PeLog) (ptKill : SpStep -> '
                'SpConfig -> PeLog) (peKeep : PeLog -> PeLog -> PeLog) (PtOrigin : SpStep -> GvProbe -> LoView '
                '-> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Nat -> Nat -> Prop) (PwCause : SpStep -> '
                'GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Nat -> Nat -> Nat -> Prop)',
                'let ask := ptAsk t a c; let keep := peKeep (ptKill t c) drop; let word := ptWord t root c; '
                'forall (p i k : Nat), Lt k n -> PeFill ask keep p i k -> And (PtOrigin t a v root c drop p i '
                'k) ((Eq Nat (word i p) (word k p) -> Falsity) -> PwCause t a v root c p i k)'),
            'PgLoss': (
                '(ptWord : SpStep -> GxPublic Nat -> SpConfig -> PeRam) (PwCause : SpStep -> GvProbe -> LoView '
                '-> GxPublic Nat -> SpConfig -> Nat -> Nat -> Nat -> Prop) (PtOrigin : SpStep -> GvProbe -> '
                'LoView -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Nat -> Nat -> Prop)',
                'forall (G : Prop), (forall (p i : Nat), PtOrigin t a v root c drop p i k -> (Eq Nat (ptWord t '
                'root c i p) (ptWord t root c k p) -> Falsity) -> PwCause t a v root c p i k -> G) -> G'),
            'PgCost': (
                '(PlLog : PeLog -> PeLog -> PeLog -> PeRam -> Nat -> Nat -> Prop) (PnMeasure : SpStep -> '
                'GvProbe -> SpConfig -> PeLog -> Nat -> Prop) (ptAsk : SpStep -> GvProbe -> SpConfig -> PeLog) '
                '(ptKill : SpStep -> SpConfig -> PeLog) (ptWord : SpStep -> GxPublic Nat -> SpConfig -> PeRam)',
                'And (forall (p k : Nat), PlLog (ptAsk t a c) (ptKill t c) drop (ptWord t root c) p k) (forall '
                '(k : Nat), PnMeasure t a c drop k)'),
            'PgChoice': (
                '(PrReceipt : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> '
                'Prop) (PlPolicy : PeLog -> PeLog -> PeRam -> Nat -> Prop) (ptAsk : SpStep -> GvProbe -> '
                'SpConfig -> PeLog) (ptKill : SpStep -> SpConfig -> PeLog) (ptWord : SpStep -> GxPublic Nat -> '
                'SpConfig -> PeRam) (peKeep : PeLog -> PeLog -> PeLog) (PtQuiet : PeLog -> PeLog -> PeRam -> '
                'Nat -> Prop) (pnFull : PeLog)',
                'let ask := ptAsk t a c; let kill := ptKill t c; let word := ptWord t root c; let good := '
                'PrReceipt step t a root c drop n; And (PrReceipt step t a root c pnFull n) (And (PtQuiet ask '
                '(peKeep kill drop) word n -> good) (PlPolicy ask kill word n -> good))'),
            'OaReport': (
                '(OaEvery : DdFetch -> SeImage -> SpStep -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic '
                'Nat -> SpConfig -> Nat -> Prop) (VsLeast : SpStep -> (SpConfig -> Bit) -> SpConfig -> Nat -> '
                'Nat -> Prop) (ocTest : LoView -> GxPublic Nat -> GvProbe -> SpStep -> SpConfig -> Bit) '
                '(OaLimit : LoView -> GxPublic Nat -> GvProbe -> SpStep -> SpConfig -> Nat -> Nat -> Prop) '
                '(GvEqual : SpStep -> SpStep -> SpConfig -> Nat -> Prop) (OaStop : LoView -> GxPublic Nat -> '
                'GvProbe -> SpStep -> SpStep -> SpConfig -> Nat -> Nat -> Prop)',
                'And (VsLeast t (ocTest v root a t) c n j) (And (OaLimit v root a t c n j) (And (GvEqual s t c '
                'j) (And (OaEvery d i s t bill a v root c j) (Lt j n -> OaStop v root a s t c n j))))'),
            'PgInspect': (
                '(OaReport : DdFetch -> SeImage -> SpStep -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic '
                'Nat -> SpConfig -> Nat -> Nat -> Prop) (PgRun : PrEngine -> SpStep -> GvProbe -> LoView -> '
                'GxPublic Nat -> SpConfig -> Nat -> Prop) (mdAsk : DdFetch -> GxPublic Nat -> GxDevice -> '
                '(SpConfig -> Bit) -> GxInterrupt -> GvProbe) (mdRun : DdFetch -> SxPermit -> GxPublic Nat -> '
                'GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep) (prCPU : DdFetch -> GxPublic Nat -> '
                'GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> PrEngine)',
                'forall (d : DdFetch) (i : SeImage) (s bill : SpStep) (v : LoView) (root : GxPublic Nat) (dev :'
                ' GxDevice) (irq : SpConfig -> Bit) (send : GxInterrupt) (c : SpConfig) (n j : Nat), let a := '
                'mdAsk d root dev irq send; let t := mdRun d gvAll root dev irq send; OaReport d i s t bill a v'
                ' root c n j -> PgRun (prCPU d root dev irq send) t a v root c j'),
        }
        for module, proof, owner, sites in (
            ('Unique', 'pgUnique', 'PlFirst', (
                ('PlAll b i', 'PlAll b n'), ('(b i)', '(b n)'))),
            ('Compare', 'pgCompare', 'pgTest', (
                ('Bit k', 'Bit (succ k)'), ('c drop Bit', 'c (fun (i : Nat) => drop k) Bit'))),
            ('Compare', 'pgCompare', 'pgCheck', (
                ('hot data (prWord root x)', 'hot data data'), ('prSelect hot', 'prSelect (fun (p : Nat) => no)'))),
            ('Proof', 'pgReplay', 'PgReplay', (
                ('drop i;', 'drop n;'), ('PlExact check n i', 'PlExact check i n'))),
            ('Proof', 'pgAnswer', 'PgAnswer', (
                ('PlAudit t a v root c drop n i', 'PlAudit t a v root c drop i n'),
                ('PgLoss t a v root c drop i', 'PgLoss t a v root c drop n'))),
            ('Proof', 'pgOrigin', 'PgOrigin', (
                ('keep p i k', 'keep p k i'), ('word k p', 'word i p'))),
            ('Blame', 'pgLoss', 'PgLoss', (
                ('c i p', 'c k p'), ('PwCause t a v root c p i k', 'PwCause t a v root c p k i'))),
            ('Cost', 'pgCost', 'PgCost', (
                ('c) p k', 'c) k p'), ('drop k)', 'drop (succ k))'))),
            ('Choose', 'pgChoice', 'PgChoice', (
                ('c pnFull n', 'c drop n'), ('PlPolicy ask kill', 'PlPolicy kill ask'))),
            ('Pass', 'pgOpen', 'OaReport', (
                ('VsLeast t', 'VsLeast s'), ('OaEvery d i s t bill', 'OaEvery d i s bill t'))),
            ('Proof', 'pgInspect', 'PgInspect', (
                ('t a v root c j', 't a v root c n'), ('s t bill', 's bill t'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Pageant' + module, proof, owner, *sites[0], more=sites[1:],
                          factory=wires.get(owner), reject='plfNext' if owner == 'PlFirst' else None)

    def test_coherent_snoop_controls(self):
        # Parenthesize function-valued results in the existing Eq witness.
        factory = self.quay_factory

        def wire(owner, line, params, expected):
            head, body = line.split(':=', 1)
            prefix, result = head.rsplit(' : ', 1)
            if '->' in result:
                line = f'{prefix} : ({result.strip()}) :={body}'
            return factory(owner, line, params, expected)

        self.quay_factory = wire
        self.addCleanup(delattr, self, 'quay_factory')
        pair = self.pair
        cell = ('(quAny : LoView -> Nat -> Bit) (pwAt : Nat -> Nat -> Nat)',
                'quAny (fun (i : Nat) => beq (pwAt b i) y) eight')
        chain = ('(awAddr : (W64 -> Nat) -> Nat -> Nat -> Nat -> Nat) '
                 '(awFrame : (W64 -> Nat) -> Nat -> Nat) (quCell : Nat -> Nat -> Bit)',
                 '''natRec (fun (n : Nat) => Nat -> Nat -> Bit) (fun (a s : Nat) => no)
    (fun (n : Nat) (next : Nat -> Nat -> Bit) (a s : Nat) =>
      let b := awAddr lit p a s;
      orB (quCell b y) (next (awFrame lit (x b (lit 0x0))) (natSub s (lit 0x9))))''')
        bus = ('(orB : Bit -> Bit -> Bit) (maMemory : SpMap -> SpMap) (gmRead : SpMap -> AvMem) (alLit : W64 -> Nat) '
               '(awNoCreate : Nat -> AvMem -> Nat -> Nat) (quCell : Nat -> Nat -> Bit) '
               '(quChain : (W64 -> Nat) -> AvMem -> Nat -> Nat -> Nat -> Nat -> Nat -> Bit) '
               '(awFrame : (W64 -> Nat) -> Nat -> Nat)',
               'let x := gmRead (maMemory m); orB (quCell (awNoCreate r x p) y) '
               '(quChain alLit x p y four (awFrame alLit r) (alLit 0x27))')
        hit = ('(quAny : LoView -> Nat -> Bit) (quBus : Nat -> SpMap -> Nat -> Nat -> Bit) '
               '(meWrite : MeTag -> Nat -> Nat)',
               'gvRec (fun (q : GvAsk) => Bit) no (fun (t : MeTag) (a d k : Nat) => '
               'quAny (fun (i : Nat) => quBus r m p (loc (add d i))) (meWrite t k))')
        pair('QuarkMark', 'quMark', 'quAny', 'orB prev (f i)', 'f i',
             more=(('f i', 'f zero'),))
        pair('QuarkMark', 'quFind', 'quAny', ') no', ') yes',
             more=(('f i', 'f (succ i)'),))
        pair('QuarkCell', 'quIn', 'quCell', 'pwAt b i', 'pwAt b zero', cell,
             more=(('eight', 'four'),))
        pair('QuarkCell', 'quOut', 'quCell', 'pwAt b i', 'pwAt y i', cell,
             more=(('eight', '(succ eight)'),))
        pair('QuarkAncestors', 'quTip', 'quChain', 'x b', 'x a', chain,
             more=(('lit 0x9', 'lit 0x8'),))
        pair('QuarkChildren', 'quTop', 'quChain', 'lit p a s', 'lit y a s', chain,
             more=(('quCell b y', 'quCell a y'),))
        pair('QuarkPath', 'quInPath', 'quBus', 'awNoCreate r x p', 'awNoCreate r x y', bus,
             more=(('four', '(succ four)'),))
        pair('QuarkPath', 'quOutPath', 'quBus', 'awFrame alLit r', 'awFrame alLit p', bus,
             more=(('0x27', '0x1e'),))
        pair('QuarkDetect', 'quHitIn', 'quHit', 'add d i', 'add a i', hit,
             more=(('loc (add d i)', 'loc d'),))
        pair('QuarkReport', 'quHitOut', 'quHit', 'loc (add d i)', 'add d i', hit,
             more=(('meWrite t k', 'k'),))
        pair('QuarkFrame', 'quStable', 'pwAt', 'zero) i', 'zero) zero',
             ('(maFlat : Nat -> Nat) (add : Nat -> Nat -> Nat)', 'maFlat (add (add b zero) i)'))
        pair('QuarkProof', 'quLaw', 'quHit', 'quBus r m p', 'quBus r loc p', hit)

    def test_coherent_bus(self):
        self.pair('QuickDrop', 'qrMove', 'QrSlots', 'loc (add a i)', 'loc i',
                  more=(('f (add a i)', 'f i'), ('Lt i n', 'Lt i a')), reject='qrmAny')
        self.pair('QuickScatter', 'qrStore', 'mbScatter', 'out j', 'm j',
                  more=(('loc j', 'loc i'), ('upd prior', 'upd m')))

        # Concrete mismatches expand the address and execution recursors past
        # budget. Check the same operand wiring before specializing the helpers.
        cpu = ('(gaRam : SpConfig -> SpMap) (mdInput : Nat -> SpConfig -> SpConfig) (gePC : Nat) '
               '(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
               '(mdLock : SxPermit -> SpConfig -> SxPermit) (pxPack : SpMap -> SpMap -> GvAsk -> Bit -> SpTick -> SpTick) '
               '(pbRead : SpMap -> SpMap -> SpMap) (gvPass : SxPermit -> SpConfig -> GvAsk -> Bit) '
               '(pxLinked : SpMap -> Nat -> SiImage -> SxPermit -> GxDevice -> '
               '(SpConfig -> Bit) -> GxInterrupt -> SpConfig -> SpTick)',
               'fun (u : SpMap) (c : SpConfig) => let m := gaRam c; '
               'let x := mdInput (gxPublic Nat root c) c; let q := vsProbe d gePC dev irq send x; '
               'pxPack u m q (gvPass g c q) (pxLinked (pbRead u m) gePC (d gePC x) (mdLock g c) dev irq send x)')
        for module, proof, owner, factory, sites in (
            ('Read', 'qrLoad', 'pbRead', ('(pbLoc : SpMap -> SpMap)', 'fun (a : Nat) => m (pbLoc u a)'), (
                ('pbLoc u', 'pbLoc m'), ('m (pbLoc', 'u (pbLoc'))),
            ('Goal', 'qrLoc', 'pbLoc', (
                '(adRegion : Nat -> Bit) (aiBase maOffset maFlat paFrame : Nat -> Nat)',
                'fun (a : Nat) => pick Nat (adRegion a) (add (paFrame (u (aiBase a))) (maOffset a)) (maFlat a)'), (
                ('aiBase a', 'a'), ('maOffset a', 'a'), ('maFlat a', 'zero'))),
            ('Slots', 'qrLanes', 'QrWord', (
                '(paTouch : Nat -> GvAsk -> Bit) (paWord : Nat -> SpMap -> Nat -> Nat)',
                'forall (p : Nat), Holds (paTouch p q) -> Eq Nat (u p) (paWord r m p)'), (
                ('u p', 'm p'), ('r m p', 'r u p'))),
            ('Proof', 'qrBus', 'PbData', (
                '(meRead meWrite : MeTag -> Nat -> Nat) (pbRead : SpMap -> SpMap -> SpMap) '
                '(maRead maReal : Nat -> SpMap -> SpMap) (pbLoc : SpMap -> SpMap) '
                '(srLoad : SpMap -> Nat -> Nat -> Nat) (mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> SpMap)',
                'let n := meRead t k; let e := meWrite t k; '
                'And (Eq Nat (srLoad (pbRead u m) a n) (srLoad (maRead r m) a n)) '
                '(forall (out : SpMap), Eq SpMap (mbScatter (pbLoc u) m out d e) (mbScatter (maReal r m) m out d e))'), (
                ('m) a n) (srLoad', 'm) d n) (srLoad'), ('m out d e) (mbScatter', 'm out a e) (mbScatter'))),
            ('Goal', 'qrGate', 'qrCPU', cpu, (
                ('pxPack u m', 'pxPack m m'), ('pbRead u m', 'pbRead m m'))),
            ('Issue', 'qrData', 'qrCPU', cpu, (
                ('gvPass g c q', 'yes'), ('mdLock g c', 'g'))),
            ('Proof', 'qrTick', 'qrCPU', cpu, (
                ('pxPack u m', 'pxPack u u'), ('pbRead u m', 'pbRead u u'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Quick' + module, proof, owner, *sites[0], factory, more=sites[1:])

    def test_coherent_mask_controls(self):
        # Direct mismatches outside qtFlag exhausted conversion fuel. Check
        # operand wiring symbolically in each complete, checked proof slice.
        class MaskControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                for result in ('Nat -> LoView', 'GvAsk -> LoView', 'GvAsk -> SpMap'):
                    line = line.replace(f' : {result} :=', f' : ({result}) :=')
                return super().quay_factory(owner, line, params, expected)

        control = MaskControl()
        control.work, control.cut = self.work, self.cut
        wiring = {
            'qtMarks': (
                '(qtAdd : Nat -> SpMap -> Nat -> LoView -> LoView) (add : Nat -> Nat -> Nat)',
                'natRec (fun (n : Nat) => LoView) (fun (p : Nat) => no) '
                '(fun (j : Nat) (prior : LoView) => qtAdd r m (loc (add d j)) prior)'),
            'qtAdd': (
                '(quBus : Nat -> SpMap -> Nat -> Nat -> Bit) (orB : Bit -> Bit -> Bit)',
                'fun (p : Nat) => orB (prior p) (quBus r m p y)'),
            'qtHits': (
                '(qtMarks : Nat -> SpMap -> SpMap -> Nat -> Nat -> LoView) (meWrite : MeTag -> Nat -> Nat)',
                'gvRec (fun (q : GvAsk) => LoView) (fun (p : Nat) => no) '
                '(fun (t : MeTag) (a d k : Nat) => qtMarks r m loc d (meWrite t k))'),
            'mbWrite': (
                '(mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> SpMap) '
                '(maReal : Nat -> SpMap -> SpMap) (meWrite : MeTag -> Nat -> Nat)',
                'gvRec (fun (q : GvAsk) => SpMap) m (fun (tag : MeTag) (src dst k : Nat) => '
                'mbScatter (maReal r m) m out dst (meWrite tag k))'),
            'mdOut': (
                '(mdPut : SpMap -> SpConfig -> SpConfig) (mbWrite : Nat -> SpMap -> SpMap -> GvAsk -> SpMap) '
                '(gaRam : SpConfig -> SpMap)',
                'mdPut (pick SpMap pass (mbWrite r m (gaRam d) q) m) d'),
            'prWord': (
                '(paWord : Nat -> SpMap -> SpMap) (gaRam : SpConfig -> SpMap)',
                'paWord (gxPublic Nat root x) (gaRam x)'),
            'qtBlock': (
                '(qtFlag : Nat -> Nat -> LoView -> LoView) (qtHits : Nat -> SpMap -> SpMap -> GvAsk -> LoView)',
                'qtFlag r next (qtHits r m loc q)'),
            'qeBlock': (
                '(qtBlock : Nat -> SpMap -> SpMap -> GvAsk -> Nat -> LoView) '
                '(ocRoot : GxPublic Nat -> SpConfig -> Nat) (nsPost : SpConfig -> SpTick -> SpConfig)',
                'qtBlock (ocRoot root x) (gaRam x) loc q (ocRoot root (nsPost x z))'),
            'mdIssue': (
                '(mdPack : Nat -> SpMap -> GvAsk -> Bit -> SpTick -> SpTick) '
                '(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
                '(mdInput : Nat -> SpConfig -> SpConfig) (gePC : Nat) (gvPass : SxPermit -> SpConfig -> GvAsk -> Bit)',
                'let x := mdInput r c; let q := vsProbe d gePC dev irq send x; '
                'mdPack r (gaRam c) q (gvPass p c q) (ddStream d gePC (mdLock p c) dev irq send x)'),
        }
        for module, proof, owner, sites in (
            ('Rows', 'qtRows', 'qtMarks', (
                ('=> no', '=> yes'), ('add d j', 'add d (succ j)'))),
            # Drop earlier physical hits, ignore the final site, or test the wrong line.
            ('View', 'qtView', 'qtAdd', (
                ('prior p', 'no'), ('quBus r m p y', 'no'), ('p y)', 'y p)'))),
            ('View', 'qtBits', 'qtHits', (
                ('loc d', 'loc a'), ('meWrite t k', 'k'))),
            ('Mask', 'qtMove', 'qtHits', (
                ('=> no', '=> yes'), ('loc d', 'loc (succ d)'))),
            ('Exact', 'qtHit', 'qtHits', (('r m loc d', 'r m m d'),)),
            ('Flag', 'qtOff', 'qtFlag', (
                ('beq r next', 'beq r r'), ('hit p', 'no'))),
            ('Flag', 'qtOn', 'qtFlag', (('notB (beq r next)', 'beq r next'),)),
            ('Free', 'qtWrite', 'mbWrite', (
                ('SpMap) m', 'SpMap) out'), ('out dst', 'out src'))),
            ('Pack', 'qtPack', 'mdOut', (
                ('q) m)', 'q) (gaRam d))'), ('SpMap pass', 'SpMap yes'))),
            ('Root', 'qtRoot', 'prWord', (('gxPublic Nat root x', 'zero'),)),
            ('Proof', 'qtExact', 'qtBlock', (
                ('r next', 'r r'), ('m loc q', 'm loc gvSkip'))),
            ('Proof', 'qtSave', 'qeBlock', (
                ('nsPost x z', 'x'), ('loc q', 'loc gvSkip'))),
            ('Proof', 'qtStep', 'mdIssue', (
                ('gvPass p c q', 'yes'), ('gvPass p c q', 'no'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                control.pair('Quota' + module, proof, owner, *sites[0], wiring.get(owner), more=sites[1:])

    def test_coherent_time(self):
        for module, proof, owner, sites in (
            ('Free', 'qeFree', 'qePlus', (
                ('block p', 'voluntary p'), ('block p', 'block (succ p)'))),
            ('Path', 'qePath', 'QeLink', (
                ('keep k p', 'keep p k'), ('word (succ k)', 'word k'))),
            ('Path', 'qePath', 'PeKept', (
                ('Le j k', 'Lt j k'), ('Lt k n', 'Le k n'))),
            ('Read', 'qeRead', 'peRead', (
                ('keep word k p)', 'keep word p k)'), ('(word k p)', '(word p k)'))),
            ('Quiet', 'qeQuiet', 'PeFill', (
                ('Miss ask keep j', 'Miss ask keep n'), ('keep p j n', 'keep p n j'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                consumer = {'qePlus': 'qefPlus', 'peRead': 'peBorn'}.get(owner)
                self.pair('Quench' + module, proof, owner, *sites[0], more=sites[1:], reject=consumer)

    def test_coherent_time_wiring(self):
        # Concrete time shifts unfold the entire machine on mismatch. Keep
        # the timeline symbolic and specialize back in each real closure.
        after = '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
        self.pair('QuenchActive', 'qePair', 'qeReal', 'ocRoot root x', 'succ (ocRoot root x)',
                  factory=('(maReal : Nat -> SpMap -> SpMap)', 'maReal (ocRoot root x) (gaRam x)'))

        for module, proof, old, new in (
            ('Time', 'qeNext', 't c k', 't c (succ k)'),
            ('Active', 'qeAgree', 'gaRam x', 'gaRam c'),
            ('Proof', 'qeLink', 'root x', 'root c'),
        ):
            with self.subTest(proof=proof):
                self.pair('Quench' + module, proof, 'ptWord', old, new, factory=(
                    after + '(paWord : Nat -> SpMap -> SpMap) (gaRam : SpConfig -> SpMap) '
                    '(ocRoot : GxPublic Nat -> SpConfig -> Nat)',
                    'fun (k : Nat) => let x := gvAfter t c k; paWord (ocRoot root x) (gaRam x)'))

        for module, proof, old, new in (
            ('Data', 'qeTick', 'ptAsk t a c', 'drop'),
            ('Proof', 'qeFresh', 't c) drop', 't c) (ptAsk t a c)'),
            ('Proof', 'qeTrace', 'ptKill t c', 'ptAsk t a c'),
            ('Proof', 'qeUse', 'ptAsk t a c', 'ptKill t c'),
        ):
            with self.subTest(proof=proof):
                self.pair('Quench' + module, proof, 'ptRead', old, new, factory=(
                    '(SpStep GvProbe SpConfig PeLog PeRam : Type) (GxPublic : Type -> Type) '
                    '(ptWord : SpStep -> GxPublic Nat -> SpConfig -> PeRam) '
                    '(peRead : PeLog -> PeLog -> PeRam -> PeRam) (peKeep : PeLog -> PeLog -> PeLog) '
                    '(ptAsk : SpStep -> GvProbe -> SpConfig -> PeLog) (ptKill : SpStep -> SpConfig -> PeLog)',
                    'peRead (ptAsk t a c) (peKeep (ptKill t c) drop) (ptWord t root c)'))

    def test_coherent_steps(self):
        # Direct negative conversion unfolds the machine until budget exhaustion.
        # Check each real proof again at the specialization, then vary only wiring.
        class StepControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                # Eq takes the entire applied observer type as its first argument.
                lifted = super().quay_factory(owner, line, params, expected)
                return re.sub(r'Eq PrObserve (A|SpMap) ', r'Eq (PrObserve \1) ', lifted)

        check = StepControl()
        check.subTest = self.subTest
        check.work, check.cut = self.work, self.cut
        read = ('(shFinal : SpHistory -> SpConfig) (prWord : GxPublic Nat -> SpConfig -> SpMap) '
                '(prSelect : LoView -> SpMap -> SpMap -> SpMap) ')
        for module, proof, owner, params, expected, sites in (
            ('QuietMask', 'qiMask', 'qeBlock',
             '(qtBlock : Nat -> SpMap -> SpMap -> GvAsk -> Nat -> LoView) '
             '(ocRoot : GxPublic Nat -> SpConfig -> Nat)',
             'qtBlock (ocRoot root x) (gaRam x) loc q (ocRoot root (nsPost x z))', (
                 ('(nsPost x z)', 'x'), ('(gaRam x) loc', '(gaRam x) (gaRam x)'))),
            ('QuietCycle', 'qiMore', 'qiDo',
             read + '(qiCycle : GvProbe -> GxPublic Nat -> forall (B: Type), PrObserve B -> SpHistory -> LoView -> SpMap -> Nat -> SpTick -> LoView -> B) '
             '(qeExtra : GxPublic Nat -> SpConfig -> GvAsk -> SpTick -> SpMap -> LoView -> LoView) '
             '(pbLoc : SpMap -> SpMap)',
             'fun (h : SpHistory) (hot : LoView) (data : SpMap) (bill : Nat) => '
             'let x := shFinal h; let u := prSelect hot data (prWord root x); let z := step u x; '
             'qiCycle a root A see h hot data bill z (qeExtra root x (a x) z (pbLoc u) (drop k))', (
                 ('step u x', 'step data x'), ('step u x', 'step (prWord root x) x'),
                 ('pbLoc u', 'pbLoc data'), ('pbLoc u', 'u'),
                 ('drop k', 'drop zero'), ('(drop k)', 'hot'),
                 ('hot data bill', 'hot u bill'), ('hot data bill', 'hot data zero'))),
            ('QuietCycle', 'qiMore', 'prCycle',
             '(shFinal : SpHistory -> SpConfig) (pnAsk : GvAsk -> LoView) (add : Nat -> Nat -> Nat) '
             '(prAppend : SpHistory -> SpConfig -> SpTick -> SpHistory) '
             '(prHot : LoView -> LoView -> LoView -> LoView) '
             '(prData : LoView -> LoView -> LoView -> SpMap -> SpMap -> SpMap) '
             '(prMiss : LoView -> LoView -> LoView) (pnCount : LoView -> Nat -> Nat) '
             '(asTop : Nat) (pvKill : SpConfig -> SpTick -> LoView) (prWord : GxPublic Nat -> SpConfig -> SpMap) ',
             'let x := shFinal h; let ask := pnAsk (a x); '
             'let keep := fun (p : Nat) => notB (orB (pvKill x z p) (drop k p)); '
             'see (prAppend h x z) (prHot ask keep hot) (prData ask keep hot data (prWord root x)) '
             '(add bill (pnCount (prMiss ask hot) asTop))', (
                 ('prAppend h x z', 'h'), ('prMiss ask hot', 'prMiss hot ask'),
                 ('add bill', 'add zero'), ('prHot ask keep hot', 'prHot ask hot hot'),
                 ('prData ask keep hot', 'prData ask keep ask'))),
            ('QuietLaw', 'qiLaw', 'QiCycle',
             '(prOracle : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> forall (B: Type), Nat -> PrObserve B -> B) '
             '(qeLog : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> PeLog) '
             '(qiDo : PrEngine -> GvProbe -> GxPublic Nat -> PeLog -> Nat -> '
             'forall (A: Type), PrObserve A -> PrObserve A)',
             'let run := prOracle t a root c (qeLog t a root c drop); '
             'forall (A : Type) (see : PrObserve A), Eq A (run A k (qiDo step a root drop k A see)) '
             '(run A (succ k) see)', (
                 ('drop k A', 'drop zero A'), ('(succ k)', 'k'))),
            ('QuietProof', 'qiEqual', 'qiCycle',
             '(prCycle : GvProbe -> GxPublic Nat -> PeLog -> Nat -> forall (A: Type), '
             'PrObserve A -> SpHistory -> LoView -> SpMap -> Nat -> SpTick -> A)',
             'prCycle a root (fun (i : Nat) => mask) zero A see h hot data bill z', (
                 ('=> mask', '=> hot'), ('hot data bill', 'hot data (succ bill)'))),
            ('QuietProof', 'qiWindow', 'qiRead',
             read + '(gaRam : SpConfig -> SpMap)',
             'fun (h : SpHistory) (hot : LoView) (data : SpMap) (bill : Nat) => '
             'prSelect hot data (prWord root (shFinal h))', (
                 ('prSelect hot data', 'prSelect hot (gaRam (shFinal h))'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                check.pair(module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_coherent_snapshots(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct conversion of mismatched snapshots exhausts the checker.
        # Check the same bodies against symbolic port equations first.
        class SnapshotControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                line = re.sub(r' : (PrObserve \w+) :=', r' : (\1) :=', line)
                return super().quay_factory(owner, line, params, expected)

        control = SnapshotControl()
        control.work, control.cut = self.work, self.cut
        observe = 'fun (h : SpHistory) (hot : LoView) (data : SpMap) (bill : Nat) => '
        select = ('(prSelect : LoView -> SpMap -> SpMap -> SpMap) '
                  '(prWord : GxPublic Nat -> SpConfig -> SpMap) ')
        final = '(shFinal : SpHistory -> SpConfig)'
        wiring = {
            'prOracle': ('(spRun : SpStep -> Nat -> SpConfig -> SpHistory) '
                         '(ptAsk : SpStep -> GvProbe -> SpConfig -> PeLog) '
                         '(ptKill : SpStep -> SpConfig -> PeLog) '
                         '(peKeep peHot : PeLog -> PeLog -> PeLog) '
                         '(ptWord : SpStep -> GxPublic Nat -> SpConfig -> PeRam) '
                         '(peBits : PeLog -> PeLog -> PeRam -> PeRam) '
                         '(pnBill : PeLog -> PeLog -> Nat -> Nat)',
                         'let ask := ptAsk t a c; let keep := peKeep (ptKill t c) drop; '
                         'see (spRun t k c) (peHot ask keep k) (peBits ask keep (ptWord t root c) k) '
                         '(pnBill ask keep k)'),
            'prPrice': ('', observe + 'bill'),
            'qiValid': ('', observe + 'hot'),
            'qiData': ('', observe + 'data'),
            'qiRead': (select + final, observe + 'prSelect hot data (prWord root (shFinal h))'),
            'qiProbe': (final, observe + 'a (shFinal h)'),
            'qiRoot': ('(ocRoot : GxPublic Nat -> SpConfig -> Nat)', observe + 'ocRoot root (shFinal h)'),
            'prIssue': (select + final, observe + 'let x := shFinal h; step (prSelect hot data (prWord root x)) x'),
            'pbLoc': ('(aiBase maOffset maFlat paFrame : Nat -> Nat) (add : Nat -> Nat -> Nat) '
                      '(adRegion : Nat -> Bit)', 'fun (a : Nat) => pick Nat (adRegion a) '
                      '(add (paFrame (u (aiBase a))) (maOffset a)) (maFlat a)'),
        }
        for module, proof, owner, old, first, second in (
            ('History', 'qiHistory', 'prOracle', 'spRun t k c', 'spRun t (succ k) c', 'spRun t zero c'),
            ('History', 'qiCost', 'prPrice', '=> cost', '=> zero', '=> succ cost'),
            ('Lines', 'qiHot', 'qiValid', '=> hot', '=> fun (p : Nat) => no',
             '=> fun (p : Nat) => hot (succ p)'),
            ('Lines', 'qiBits', 'qiData', '=> data', '=> fun (p : Nat) => bill',
             '=> fun (p : Nat) => data (succ p)'),
            ('Lines', 'qiLines', 'qiRead', 'prSelect hot data (prWord root (shFinal h))',
             'data', 'prWord root (shFinal h)'),
            ('Probe', 'qiAsk', 'qiProbe', 'a (shFinal h)', 'gvSkip',
             'a (spFold SpConfig (fun (c : SpConfig) => c) '
             '(fun (c : SpConfig) (b : Bit) (t : MeTag) (xs : NList) (k : Nat) (d : SpConfig) => c) h)'),
            ('Probe', 'qiRootAt', 'qiRoot', 'ocRoot root (shFinal h)', 'bill', 'data bill'),
            ('Probe', 'qiIssue', 'prIssue', 'prSelect hot data (prWord root x)',
             'data', 'prWord root x'),
            ('Slots', 'qiSlot', 'pbLoc', 'u (aiBase a)', 'u a', 'u (aiBase (succ a))'),
            ('Proof', 'qiStore', 'qiRead', 'prSelect hot data',
             'prSelect hot (fun (p : Nat) => data (succ p))',
             'prSelect (fun (p : Nat) => hot (succ p)) data'),
            ('Proof', 'qiState', 'prPrice', '=> cost', '=> data cost', '=> data zero'),
        ):
            with self.subTest(proof=proof):
                control.pair('Quiet' + module, proof, owner, old, first,
                             factory=wiring[owner], more=((old, second),))

    def test_coherent_join_controls(self):
        for module, proof, old, new in (
            ('Link', 'qvGate', 'log n h k lt', 'log n h n lt'),
            ('Test', 'qvPass', 'yesbits k s', 'yesbits n s'),
            ('Common', 'qvBoth', 'x k bound', 'x n bound'),
            ('Old', 'qvPair', 'y k h', 'y n h'),
        ):
            with self.subTest(proof=proof):
                self.pair('Quiver' + module, proof, 'theorem ' + proof, old, new)

    def test_coherent_join_wiring(self):
        # Mismatched machine states exhaust direct conversion. Lift only the
        # selected operand from the checked slice, keeping its consumer live.
        class JoinControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                context, binders, args, kind, wrong = params
                operand = expected if context.replace('@', expected) in line else wrong
                site = context.replace('@', operand)
                self.assertEqual(line.count(site), 1)
                helper = f'def qvcArg {binders} : {kind} := {operand}\n\n'
                wired = line.replace(site, context.replace('@', f'(qvcArg {args})'))
                return super().quay_factory('qvcArg', helper, '', expected) + wired

        control = JoinControl()
        control.work, control.cut = self.work, self.cut
        shifted = '(fun (j : Nat) => drop (succ j))'
        for module, proof, context, kind, args, old, new in (
            ('Granted', 'qvGranted', 'agree @)', 'Nat', 'k n', 'k', 'n'),
            ('Granted', 'qvGranted', 'qrTick d @ root', 'SxPermit', 'g', 'g', 'gvAll'),
            ('NoLoss', 'qvQuiet', 'trace) @', 'Nat', 'n', 'n', '(succ n)'),
            ('Open', 'qvPay', 'PwRoots t root c @', 'Nat', 'n', 'n', '(succ n)'),
            ('NoLoss', 'qvClean', 'drop @ trace', 'Nat', 'n', 'n', '(succ n)'),
            ('NoLoss', 'qvClean', 'c @) pay', 'PeLog', 'drop', 'drop', shifted),
            ('Link', 'qvGate', 'send @) (prLive', 'SpConfig', 'x c', 'x', 'c'),
            ('Test', 'qvPass', 'plFirst b @;', 'Nat', 'n', 'n', '(succ n)'),
            ('Common', 'qvBoth', 'qiRun @ a root c drop A k see;', 'PrEngine', 'right left', 'right', 'left'),
            ('Old', 'qvPair', 'y k h A @)', '(PrObserve A)', 'see', 'see',
             '(fun (z : SpHistory) (b : LoView) (m : SpMap) (i : Nat) => see z b m (succ i))'),
            ('Proof', 'qvTick', 'drop @ eq old', 'Nat', 'n', 'n', '(succ n)'),
            ('Proof', 'qvAll', '=> live @)', 'Nat', 'k n', 'k', 'n'),
            ('Proof', 'qvEach', 'go) @;', 'Nat', 'n', 'n', '(succ n)'),
            ('Proof', 'qvTrace', 'drop @);', 'Nat', 'n', 'n', '(succ n)'),
            ('Join', 'qvJoin', 'qvBoth @ right', 'PrEngine', 'left right', 'left', 'right'),
            ('Join', 'qvJoin', 'drop @ ready', 'Nat', 'n', 'n', '(succ n)'),
            ('Join', 'qvJoin', 'c @ trace);', 'PeLog', 'drop', 'drop', shifted),
        ):
            with self.subTest(proof=proof, context=context):
                binders = f'({args} : {kind})'
                if kind == '(PrObserve A)':
                    binders = '(A : Type) ' + binders
                    args = 'A ' + args
                control.pair('Quiver' + module, proof, 'theorem ' + proof,
                             context.replace('@', old), context.replace('@', new),
                             factory=((context, binders, args, kind, new), old))

    def test_coherent_public_controls(self):
        for module, proof, owner, old, new in (
            ('More', 'qwEach', 'theorem qwEach', 'e k (lt_le', 'e n (lt_le'),
            ('Link', 'qwMatch', 'theorem qwMatch', 'h k le', 'h n le'),
            ('Link', 'qwMatch', 'theorem qwMatch', 'e k le', 'e n le'),
            ('View', 'qwHistory', 'theorem qwHistory', 'eq k (le_refl', 'eq zero (le_refl'),
            ('View', 'qwPrice', 'theorem qwPrice', 'eq k (le_refl', 'eq zero (le_refl'),
            ('View', 'qwHot', 'theorem qwHot', 'eq k (le_refl', 'eq zero (le_refl'),
            ('Blank', 'qwGone', 'qwPlus', 'v p', 'v zero'),
            ('Blank', 'qwGone', 'qwDrop', 'drop k', 'drop (succ k)'),
        ):
            with self.subTest(proof=proof, owner=owner, site=old):
                self.pair('Quail' + module, proof, owner, old, new)

    def test_coherent_public_wiring(self):
        # Mismatched machine states exhaust direct conversion. Lift only the
        # selected operand from the checked slice, keeping its consumer live.
        class PublicControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                context, binders, args, kind, wrong = params
                operand = expected if context.replace('@', expected) in line else wrong
                site = context.replace('@', operand)
                self.assertEqual(line.count(site), 1)
                helper = f'def qwcArg {binders} : {kind} := {operand}\n\n'
                wired = line.replace(site, context.replace('@', f'(qwcArg {args})'))
                return super().quay_factory('qwcArg', helper, '', expected) + wired

        control = PublicControl()
        control.work, control.cut = self.work, self.cut
        # The proposal, not the outcome, triggers eviction even on denial.
        for module, proof, owner, context, kind, args, old, new in (
            ('Mask', 'qwMaskEq', 'qwSome', '=> @)', 'Bit', '', 'yes', 'no'),
            ('Mask', 'qwMaskEq', 'qwSome', 'Bit) @', 'Bit', '', 'no', 'yes'),
            ('Mask', 'qwMaskEq', 'qwWrite', 'meWrite t @', 'Nat', 'k d', 'k', 'd'),
            ('Mask', 'qwMaskEq', 'qwWrite', 'Bit) @', 'Bit', '', 'no', 'yes'),
            ('Mask', 'qwMaskEq', 'qwMask', 'orB (@)', 'Bit', 'q', 'qwWrite q', 'no'),
            ('Mask', 'qwMaskEq', 'qwMask', 'v @)', 'Nat', 'p r', 'p', 'r'),
            ('Mask', 'qwMaskEq', 'qwMask', 'beq r @', 'Nat', 'next r', 'next', 'r'),
            ('One', 'qwAt', 'qwDo', 'drop @)', 'Nat', 'k', 'k', '(succ k)'),
            ('One', 'qwAt', 'qwDo', 'data @ z', 'Nat', 'bill k', 'bill', 'k'),
            ('Run', 'qwEqual', 'qwRun', 'Nat) => @)', 'Bit', '', 'no', 'yes'),
            ('Run', 'qwEqual', 'qwRun', '=> zero) @', 'Nat', '', 'zero', 'one'),
            ('Run', 'qwEqual', 'qwRun', '=> @) zero', 'Nat', 'p', 'zero', 'p'),
            ('Keep', 'qwPublic', 'qwExtra', 'root (@)', 'SpConfig', 'x z', 'nsPost x z', 'x'),
            ('Proof', 'qwRunEq', 'theorem qwRunEq', 'drop @ old eq', 'Nat', 'n', 'n', 'zero'),
            ('Proof', 'qwEachEq', 'theorem qwEachEq', 'all) h) @', 'Nat', 'n', 'n', 'zero'),
        ):
            with self.subTest(proof=proof, owner=owner, context=context):
                binders = f'({args} : {kind})' if args else ''
                if args == 'q':
                    binders = '(q : GvAsk)'
                if args == 'x z':
                    binders = '(x : SpConfig) (z : SpTick)'
                control.pair('Quail' + module, proof, owner,
                             context.replace('@', old), context.replace('@', new),
                             factory=((context, binders, args, kind, new), old))

    def test_coherent_clock_controls(self):
        # Avoid expensive retirement expansion and conversion exhaustion on asks and counts.
        wires = {
            'pvKill': ('(andB : Bit -> Bit -> Bit) (pvRetired : SpConfig -> SpTick -> Bit) '
                       '(pvSite : Nat -> Nat -> Nat -> Bit) (pvPC pvArg : SpConfig -> Nat)',
                       'fun (p : Nat) => andB (pvRetired c z) (pvSite (pvPC c) (pvArg c) p)'),
            'ptAsk': ('(paTouch : Nat -> GvAsk -> Bit) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig)',
                      'fun (k p : Nat) => paTouch p (a (gvAfter t c k))'),
            'pnPrice': ('(asTop : Nat) (pnCount : LoView -> Nat -> Nat) (peMiss : PeLog -> PeLog -> PeLog)',
                        'fun (k : Nat) => pnCount (peMiss ask keep k) asTop'),
        }
        for module, proof, owner, sites in (
            ('Post', 'qlNext', 'nsPost', (('=> d)', '=> c)'),)),
            ('Kill', 'qlKill', 'pvKill', (
                ('(pvRetired c z)', 'yes'), ('(pvPC c)', '(pvArg c)'),
                ('(pvArg c) p', '(pvArg c) (succ p)'))),
            ('Mask', 'qlExtra', 'qwExtra', (
                ('root x)', 'root (nsPost x z))'), ('(nsPost x z)', 'x'))),
            ('Probe', 'qlAsk', 'ptAsk', (
                ('paTouch p', 'paTouch k'), ('t c k', 't c (succ k)'))),
            ('Lines', 'qlHit', 'peHot', (
                ('keep n p', 'ask n p'), ('prior p', 'prior n'), ('ask n p', 'ask p n'))),
            ('Miss', 'qlMiss', 'peMiss', (
                ('ask k p', 'keep k p'), ('peHot ask keep', 'peHot keep ask'),
                ('keep k p', 'keep p k'))),
            ('Price', 'qlPrice', 'pnPrice', (
                ('ask keep k', 'keep ask k'), ('ask keep k', 'ask keep (succ k)'))),
            ('Pair', 'qlPair', 'MkMatching', (
                ('spRun s i e', 'spRun s i c'), ('(a (gvAfter s e i)', '(a (gvAfter s c i)'))),
            ('Pair', 'qlPair', 'MkDirect', (('s e)', 's c)'),)),
        ):
            with self.subTest(owner=owner):
                self.pair('Quilt' + module, proof, owner, *sites[0], wires.get(owner), more=sites[1:])

    def test_coherent_bound_edges(self):
        for module, proof, owner, sites in (
            ('Hot', 'qhHot', 'peHot', (
                ('keep n p', 'keep p n'), ('prior p', 'prior n'), ('ask n p', 'ask p n'))),
            ('Miss', 'qhMiss', 'peMiss', (
                ('ask k p', 'ask p k'), ('keep k p', 'keep p k'))),
            ('More', 'qhZero', 'peNone', (('=> no', '=> yes'),)),
            ('More', 'qhMore', 'qwDrop', (
                ('drop k', 'drop zero'), ('t c k', 't c zero'))),
            ('More', 'qhMore', 'qwPlus', (('orB b (v p)', 'b'),)),
        ):
            with self.subTest(owner=owner):
                self.pair('Quake' + module, proof, owner, *sites[0], more=sites[1:])

    def test_coherent_bound_wiring(self):
        # Specialize each symbolic operand back to its real definition in the
        # positive closure. Avoid reducing the whole run or unary page range.
        bill = '(Le : Nat -> Nat -> Prop) (pnPrice : PeLog -> PeLog -> SpMap) (peMiss : PeLog -> PeLog -> PeLog) '
        bill += '(pnBill : PeLog -> PeLog -> Nat -> Nat)'
        engine = ('PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> '
                  'forall (A: Type), Nat -> PrObserve A -> A')
        for module, proof, owner, params, expected, sites in (
            ('Keep', 'qhKeep', 'qeLog',
             '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
             '(qeReal : GxPublic Nat -> SpConfig -> SpMap) '
             '(qeExtra : GxPublic Nat -> SpConfig -> GvAsk -> SpTick -> SpMap -> LoView -> LoView)',
             'fun (k : Nat) => let x := gvAfter t c k; qeExtra root x (a x) (t x) (qeReal root x) (drop k)', (
                 ('drop k', 'drop zero'), ('drop k', 'drop (succ k)'))),
            ('Total', 'qhTotal', 'pnPrice',
             '(pnCount : LoView -> Nat -> Nat) (peMiss : PeLog -> PeLog -> PeLog) (asTop : Nat)',
             'fun (k : Nat) => pnCount (peMiss ask keep k) asTop', (
                 ('asTop', 'zero'), ('ask keep k', 'ask keep zero'))),
            ('Witness', 'qhPaid', 'QhPrice', bill,
             'And (QhSub (peMiss ask x) (peMiss ask y)) (forall (n : Nat), '
             'And (Le (pnPrice ask x n) (pnPrice ask y n)) (Le (pnBill ask x n) (pnBill ask y n)))', (
                 ('pnBill ask x n', 'pnBill ask x zero'), ('pnBill ask y n', 'pnBill ask y (succ n)'))),
            ('Witness', 'qhBounded', 'PnMeasure',
             bill + ' (PaBase : Nat -> Prop) (Lt : Nat -> Nat -> Prop) '
             '(asTop : Nat) (PnMiss : PeLog -> PeLog -> PeLog -> Nat -> Prop) '
             '(ptAsk : SpStep -> GvProbe -> SpConfig -> PeLog) '
             '(ptKill : SpStep -> SpConfig -> PeLog) (peKeep : PeLog -> PeLog -> PeLog) '
             '(pnTraffic : SpStep -> GvProbe -> SpConfig -> SpMap) '
             '(pnSum : SpMap -> Nat -> Nat)',
             'let ask := ptAsk t a c; let kill := ptKill t c; let keep := peKeep kill drop; '
             'let traffic := pnTraffic t a c; And (PnMiss ask kill drop n) '
             '(And (Le (pnBill ask keep n) (pnSum traffic n)) (forall (k : Nat), '
             'And (Le (pnPrice ask keep k) (traffic k)) (forall (p : Nat), '
             'Holds (peMiss ask keep k p) -> And (PaBase p) (Lt p asTop))))', (
                 ('pnBill ask keep n', 'pnBill ask keep zero'), ('pnSum traffic n', 'pnSum traffic (succ n)'))),
            ('Cost', 'qhExact', 'qhPrice', f'(qiRun : {engine})',
             'fun (n : Nat) => qiRun step a root c drop Nat n prPrice', (
                 ('Nat n', 'Nat (succ n)'), ('drop Nat', '(fun (k : Nat) => drop zero) Nat'))),
            ('Cost', 'qhFull', 'qhBlind', f'(qwRun : {engine})',
             'fun (n : Nat) => qwRun step a root c drop Nat n prPrice', (
                 ('Nat n', 'Nat zero'), ('drop Nat', '(fun (k : Nat) => drop (succ k)) Nat'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Quake' + module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_coherent_observed(self):
        # Concrete observer mismatches unfold the recursive machine. Check
        # their wiring symbolically after checking the original full slice.
        # Group applied observer types as one argument to Eq.
        factory = self.quay_factory

        def wire(owner, line, *args):
            line = re.sub(r' : (PrObserve \w+) :=', r' : (\1) :=', line, count=1)
            return factory(owner, line, *args)

        self.quay_factory = wire
        self.addCleanup(delattr, self, 'quay_factory')
        observe = 'fun (h : SpHistory) (hot : LoView) (data : SpMap) (bill : Nat) => '
        final = '(shFinal : SpHistory -> SpConfig)'
        device = 'GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
        wires = {
            'QfLow': ('(And : Prop -> Prop -> Prop) '
                      '(qwRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> '
                      'forall (A: Type), Nat -> PrObserve A -> A) '
                      '(QfLogs QfPay : PrEngine -> GvProbe -> GxPublic Nat -> PeLog -> '
                      'SpConfig -> SpConfig -> Nat -> Prop) '
                      '(QlPair : SpStep -> GvProbe -> LoView -> SpConfig -> SpConfig -> Prop)',
                      'And (QlPair t a v c e) (forall (k : Nat), And (LoVisible v '
                      '(qwRun step a root c drop SpHistory k prHistoryOf) '
                      '(qwRun step a root e drop SpHistory k prHistoryOf)) '
                      '(And (QfLogs step a root drop c e k) (QfPay step a root drop c e k)))'),
            'QfAll': (f'(qrCPU : DdFetch -> SxPermit -> {device}PrEngine) '
                      f'(mdRun : DdFetch -> SxPermit -> {device}SpStep) '
                      f'(mdAsk : DdFetch -> {device}GvProbe) '
                      '(mdGate : LoView -> GxPublic Nat -> SxPermit) '
                      '(gxPublic : forall (T: Type), GxPublic T -> SpConfig -> T) '
                      '(seLink : Nat -> SeImage -> SiImage) (gePC : Nat) '
                      '(GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
                      '(QfLow : PrEngine -> SpStep -> GvProbe -> LoView -> SpConfig -> SpConfig -> '
                      'GxPublic Nat -> PeLog -> Prop) '
                      '(LoCfg : LoView -> SpConfig -> SpConfig -> Prop)',
                      'let irq := gxPublic Bit en; let p := mdGate v root; '
                      'let t := mdRun d p root dev irq send; let a := mdAsk d root dev irq send; '
                      'forall (c e : SpConfig) (drop : PeLog), LoCfg v c e -> '
                      'GdLoaded gePC (seLink gePC i) c -> GdLoaded gePC (seLink gePC i) e -> '
                      'QfLow (qrCPU d p root dev irq send) t a v c e root drop'),
            'qiProbe': (final, observe + 'a (shFinal h)'),
            'qfMiss': (final + ' (pnAsk : GvAsk -> LoView) (prMiss : LoView -> LoView -> LoView)',
                       observe + 'prMiss (pnAsk (a (shFinal h))) hot'),
            'qiValid': ('(no : Bit)', observe + 'hot'),
            'qfNow': ('(pnCount : LoView -> Nat -> Nat) (qfMiss : GvProbe -> PrObserve LoView) (asTop : Nat)',
                      observe + 'pnCount (qfMiss a h hot data bill) asTop'),
            'qwKeep': ('(qeKeep : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> PeLog) '
                       '(qwDrop : SpStep -> GvProbe -> SpConfig -> PeLog -> PeLog)',
                       'qeKeep t a root c (qwDrop t a c drop)'),
        }
        for module, proof, owner, sites in (
            ('QuoitAsk', 'qfAsk', 'qiProbe', (
                ('a (shFinal h)', 'gvSkip'),)),
            ('QuoitAsk', 'qfAsk', 'QlPair', (
                ('(a y)', '(a x)'), ('gvAfter t c k', 'gvAfter t c (succ k)'))),
            ('QuoitCold', 'qfCold', 'qfMiss', (
                ('(a (shFinal h))', 'gvSkip'), (') hot', ') (fun (p : Nat) => no)'),
                ('prMiss (pnAsk (a (shFinal h))) hot', 'prMiss hot (pnAsk (a (shFinal h)))'))),
            ('QuoitHistory', 'qfTrace', 'QlPair', (
                ('spRun t k e', 'spRun t k c'), ('spRun t k c', 'spRun t (succ k) c'))),
            ('QuoitLines', 'qfHot', 'qiValid', (
                ('=> hot', '=> fun (p : Nat) => hot (succ p)'),
                ('=> hot', '=> fun (p : Nat) => no'))),
            ('QuoitPrice', 'qfPay', 'qfNow', (
                ('asTop', 'bill'), ('asTop', '(succ asTop)'),
                ('(qfMiss a h hot data bill)', 'hot'),
                ('pnCount (qfMiss a h hot data bill) asTop', 'bill'))),
            ('QuoitProof', 'qfLow', 'QfLow', (
                ('QlPair t a v c e', 'QlPair t a v e c'),
                ('QlPair t a v c e', 'QlPair t a v c c'))),
            ('QuiltProof', 'qlKeep', 'QlPair', (
                ('LoCfg v x y', 'LoCfg v x x'), ('LoTick v (t x) (t y)', 'LoTick v (t y) (t x)'))),
            ('QuoitProof', 'qfAll', 'QfAll', (
                ('LoCfg v c e', 'LoCfg v e c'),)),
            ('QuiltProof', 'qlKeep', 'qwKeep', (
                ('qwDrop t a c drop', 'qwDrop t a c (fun (k : Nat) => drop (succ k))'),
                ('(qwDrop t a c drop)', 'drop'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], wires.get(owner), more=sites[1:])

    def test_coherent_order(self):
        for proof, sites in (
            ('qhLift', (
                ('Le w j', 'Le j w'), ('Le x) h', 'Le i) h'),
                ('Nat i x left', 'Nat j y right'))),
            ('qhCurve', (
                ('qhZero drop', 'qhZero peNone'),
                ('peNone drop (qhZero', 'drop drop (qhZero'),
                ('drop (qwDrop t a c drop)', 'drop drop'),
                ('qhMore t a c drop', 'qhMore t a c peNone'))),
            ('qhBound', (
                ('qhPaid ask x y', 'qhPaid ask x j'),
                ('qhPaid ask y z', 'qhPaid ask y k'),
                ('qhBlind step a', 'qhBlind t a'),
                ('qhFull step t', 'qhFull t step'),
                ('qwDrop t a c drop', 'qwDrop t a c n'))),
            ('qhAll', (
                ('qwRunEq step t', 'qwRunEq t step'),
                ('qhCurve t a', 'qhCurve step a'),
                ('qhBound step t', 'qhBound t step'))),
            ('qhFast', (
                ('@and_left (QvRun step t', '@and_left (QvRun t step'),
                ('QhBound step t', 'QhBound t step'))),
            ('qhSlow', (
                ('@and_left (QwRun step t', '@and_left (QwRun t step'),
                ('@and_right (QvRun step t', '@and_right (QvRun t step'))),
        ):
            with self.subTest(proof=proof):
                self.pair('QuakeProof', proof, 'theorem ' + proof, *sites[0], more=sites[1:])

    def test_coherent_permissions(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('QueryProof', 'qyGate', 'PbSpan', 'Lt i n', 'Lt i a')
        self.pair('QueryProof', 'qyShift', 'theorem qyShift',
                  '@eq_symm SpHistory h (spRun t', '@eq_symm SpHistory h (spRun bill',
                  more=(('@eq_symm SpTick z (t', '@eq_symm SpTick z (bill'),))
        # Specialize symbolic operations back to their real bodies in the complete
        # proof slice. Check operand selection before expanding the machine state.
        for proof, owner, params, expected, sites in (
            ('qySlot', 'MaGrant',
             '(maReal : Nat -> SpMap -> SpMap) (MaBound : LoView -> Nat -> SpMap -> Bit -> Nat -> Prop)',
             'And (Holds (v (maReal r m j))) (MaBound v r m w j)', (
                 ('maReal r m j', 'maReal r m r'),
                 ('MaBound v r m w j', 'MaBound v r m w r'))),
            ('qySlot', 'QyFresh',
             '(paWord : Nat -> SpMap -> Nat -> Nat)',
             'forall (p : Nat), Eq Nat (u p) (paWord r m p)', (
                 ('paWord r m p', 'paWord r m r'),
                 ('paWord r m p', 'paWord r u p'))),
            ('qyGate', 'PbSpan',
             '(PbGood : Nat -> SpMap -> SpMap -> Bit -> Nat -> Prop) (add : Nat -> Nat -> Nat)',
             'forall (i : Nat), Lt i n -> PbGood r m u w (add a i)', (
                 ('add a i', 'add n i'),
                 ('r m u w (add', 'r u m w (add'))),
            ('qyPay', 'QyPay',
             '(PbSpan : Nat -> SpMap -> SpMap -> Bit -> Nat -> Nat -> Prop) (maPay : LoView -> Nat -> '
             'SpMap -> Bit -> Nat -> Nat -> Bit) (pbBit : SpMap -> Bit -> LoView) (pbCheck : Nat -> '
             'SpMap -> SpMap -> Bit -> LoView) (lguardSpan : LoView -> Nat -> Nat -> Bit)',
             'forall (w : Bit) (b n : Nat), Holds (maPay v r m w b n) -> And (PbSpan r m u w b n) (And '
             '(Holds (lguardSpan (pbBit u w) b n)) (Holds (lguardSpan (pbCheck r m u w) b n)))', (
                 ('maPay v r m w b n', 'maPay v r m w n b'),
                 ('pbBit u w', 'pbBit m w'),
                 ('pbCheck r m u w', 'pbCheck r u m w'))),
            ('qyTick', 'MkChecked',
             '(gePC : Nat) (seLink : Nat -> SeImage -> SiImage) (GdLoaded : Nat -> SiImage -> SpConfig '
             '-> Prop) (mdInput : Nat -> SpConfig -> SpConfig) (GdResident : Nat -> SiImage -> SpConfig '
             '-> Prop)',
             'let l := seLink gePC i; let x := mdInput (gxPublic Nat root c) c; And (GdLoaded gePC l c) '
             '(And (GdResident gePC l x) (And (Eq SiImage (d gePC x) l) (Eq SpTick (s c) (bill c))))', (
                 ('bill c', 's c'),
                 ('GdResident gePC l x', 'GdResident gePC l c'))),
            ('qyAt', 'QyRef',
             '(MkReceipt : DdFetch -> SeImage -> SpStep -> SpStep -> GxPublic Nat -> SpConfig -> Nat -> '
             'Prop) (MnIssue : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Prop) (gvAfter '
             ': SpStep -> SpConfig -> Nat -> SpConfig) (MkStable : LoView -> SpConfig -> SpConfig -> '
             'Prop)',
             'let x := gvAfter t c n; And (MkReceipt d i t bill root c n) (And (MkStable v c x) (MnIssue '
             't a v root x))', (
                 ('gvAfter t c n', 'gvAfter bill c n'),
                 ('MkStable v c x', 'MkStable v c c'))),
            ('qyWide', 'QwRun',
             '(QwEqual QwMatch : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> '
             'Nat -> Prop) (qwDrop : SpStep -> GvProbe -> SpConfig -> PeLog -> PeLog) (QvRun : PrEngine '
             '-> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Prop) (QwLine : SpStep -> '
             'GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Prop)',
             'let v := qwDrop t a c drop; And (QvRun step t a root c v) (And (QwLine t a root c drop) '
             '(forall (n : Nat), And (QwEqual step t a root c drop n) (QwMatch step t a root c drop n)))', (
                 ('qwDrop t a c drop', 'drop'),
                 ('QwLine t a root c drop', 'QwLine t a root c v'))),
            ('qyCurrent', 'QyLive',
             '(prIssue : PrEngine -> GxPublic Nat -> PrObserve SpTick) (qiRead : GxPublic Nat -> '
             'PrObserve SpMap) (qeLog : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> PeLog) '
             '(prOracle : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> forall (A: Type), '
             'Nat -> PrObserve A -> A) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (QyFresh : Nat '
             '-> SpMap -> SpMap -> Prop) (gaRam : SpConfig -> SpMap) (ocRoot : GxPublic Nat -> SpConfig '
             '-> Nat)',
             'let run := prOracle t a root c (qeLog t a root c drop); And (Eq SpTick (run SpTick n '
             '(prIssue step root)) (t (gvAfter t c n))) (QyFresh (ocRoot root (gvAfter t c n)) (gaRam '
             '(gvAfter t c n)) (run SpMap n (qiRead root)))', (
                 ('run SpTick n', 'run SpTick zero'),
                 ('run SpMap n', 'run SpMap zero'))),
            ('qyLive', 'QyLive',
             '(prIssue : PrEngine -> GxPublic Nat -> PrObserve SpTick) (qiRead : GxPublic Nat -> '
             'PrObserve SpMap) (qeLog : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> PeLog) '
             '(prOracle : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> forall (A: Type), '
             'Nat -> PrObserve A -> A) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (QyFresh : Nat '
             '-> SpMap -> SpMap -> Prop) (gaRam : SpConfig -> SpMap) (ocRoot : GxPublic Nat -> SpConfig '
             '-> Nat)',
             'let run := prOracle t a root c (qeLog t a root c drop); And (Eq SpTick (run SpTick n '
             '(prIssue step root)) (t (gvAfter t c n))) (QyFresh (ocRoot root (gvAfter t c n)) (gaRam '
             '(gvAfter t c n)) (run SpMap n (qiRead root)))', (
                 ('gaRam (gvAfter t c n)', 'gaRam c'),
                 ('ocRoot root (gvAfter t c n)', 'ocRoot root c'))),
            ('qyBook', 'QyBook',
             '(prHistoryOf : PrObserve SpHistory) (prIssue : PrEngine -> GxPublic Nat -> PrObserve '
             'SpTick) (qiRead : GxPublic Nat -> PrObserve SpMap) (qiRun qwRun : PrEngine -> GvProbe -> '
             'GxPublic Nat -> SpConfig -> PeLog -> forall (A: Type), Nat -> PrObserve A -> A) (QyAt : '
             'DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> '
             'Nat -> SpHistory -> SpTick -> SpMap -> Prop)',
             'let H := QyAt d i t bill a v root c n; let L := qiRun step a root c drop; let R := qwRun '
             'step a root c drop; And (H (L SpHistory n prHistoryOf) (L SpTick n (prIssue step root)) (L '
             'SpMap n (qiRead root))) (H (R SpHistory n prHistoryOf) (R SpTick n (prIssue step root)) (R '
             'SpMap n (qiRead root)))', (
                 ('L SpMap', 'R SpMap'),
                 ('R SpTick', 'L SpTick'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('QueryProof', proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_coherent_receipts(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('QueryRef', 'qyrFirst', 'theorem qyrFirst', '(h n)', '(h (succ n))')
        # Concrete machine mismatches exhaust the checker. Check each complete
        # proof again with its predicate specialized from the symbolic body,
        # then reject operand changes against the independent yqWire contract.
        for proof, owner, params, expected, sites in (
            ('qyRef', 'QyRef',
             '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (MkReceipt : DdFetch -> SeImage '
             '-> SpStep -> SpStep -> GxPublic Nat -> SpConfig -> Nat -> Prop) (MkStable : LoView '
             '-> SpConfig -> SpConfig -> Prop) (MnIssue : SpStep -> GvProbe -> LoView -> GxPublic '
             'Nat -> SpConfig -> Prop)',
             'let x := gvAfter t c n; And (MkReceipt d i t bill root c n) (And (MkStable v c x) '
             '(MnIssue t a v root x))',
             (
                ('gvAfter t', 'gvAfter bill'),
                ('gvAfter t c n', 'gvAfter t c (succ n)'),
                ('i t bill', 'i bill t'),
                ('v c x', 'v c c'),
                ('MnIssue t', 'MnIssue bill'),
                ('root x', 'root c'),
             )),
            ('qyBook', 'QyBook',
             '(prHistoryOf : PrObserve SpHistory) (prIssue : PrEngine -> GxPublic Nat -> '
             'PrObserve SpTick) (qiRead : GxPublic Nat -> PrObserve SpMap) (qiRun qwRun : '
             'PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> forall (A: Type), Nat '
             '-> PrObserve A -> A) (QyAt : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> '
             'LoView -> GxPublic Nat -> SpConfig -> Nat -> SpHistory -> SpTick -> SpMap -> Prop)',
             'let H := QyAt d i t bill a v root c n; let L := qiRun step a root c drop; let R := '
             'qwRun step a root c drop; And (H (L SpHistory n prHistoryOf) (L SpTick n (prIssue '
             'step root)) (L SpMap n (qiRead root))) (H (R SpHistory n prHistoryOf) (R SpTick n '
             '(prIssue step root)) (R SpMap n (qiRead root)))',
             (
                ('L SpHistory n', 'R SpHistory n'),
                ('L SpTick n', 'R SpTick n'),
                ('L SpMap n', 'R SpMap n'),
                ('R SpHistory n', 'L SpHistory n'),
                ('R SpTick n', 'L SpTick n'),
                ('R SpMap n', 'L SpMap n'),
             )),
            ('qyBoth', 'QyBoth',
             '(gePC : Nat) (seLink : Nat -> SeImage -> SiImage) (QhRun : PrEngine -> SpStep -> '
             'GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Prop) (mdGate : LoView -> GxPublic '
             'Nat -> SxPermit) (mdRun : DdFetch -> SxPermit -> GxPublic Nat -> GxDevice -> '
             '(SpConfig -> Bit) -> GxInterrupt -> SpStep) (mdAsk : DdFetch -> GxPublic Nat -> '
             'GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) (qrCPU : DdFetch -> '
             'SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
             'PrEngine) (GdLoaded : Nat -> SiImage -> SpConfig -> Prop) (mdLedger : SiImage -> '
             'LrActions -> SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> '
             'GxInterrupt -> SpStep) (QyBook : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe '
             '-> LoView -> GxPublic Nat -> SpConfig -> Nat -> PrEngine -> PeLog -> Prop)',
             'let irq := gxPublic Bit en; let p := mdGate v root; let t := mdRun d p root dev irq '
             'send; let bill := mdLedger (seLink gePC i) plan p root dev irq send; let a := mdAsk '
             'd root dev irq send; let step := qrCPU d p root dev irq send; forall (c : '
             'SpConfig), GdLoaded gePC (seLink gePC i) c -> forall (drop : PeLog), And (QhRun '
             'step t a root c drop) (forall (n : Nat), QyBook d i t bill a v root c n step drop)',
             (
                ('GdLoaded gePC', 'GdLoaded (succ gePC)'),
                ('mdLedger (seLink gePC', 'mdLedger (seLink (succ gePC)'),
                ('i) plan p', 'i) lrDone p'),
                ('i t bill', 'i bill t'),
                ('c n step', 'c (succ n) step'),
             )),
            ('qyAdapt', 'QyAdapt',
             '(gePC : Nat) (seLink : Nat -> SeImage -> SiImage) (DdLoads : DdFetch -> SeImage -> '
             'Prop) (MkLaw : DdFetch -> SeImage -> LrActions -> LoView -> GxPublic Nat -> '
             'GxDevice -> GxPublic Bit -> GxInterrupt -> Prop) (MiFit : SiImage -> Prop) '
             '(QyInstall : DdFetch -> SeImage -> LrActions -> Prop)',
             'forall (d : DdFetch) (i : SeImage) (plan : LrActions), DdLoads d i -> MiFit (seLink '
             'gePC i) -> (forall (v : LoView) (root : GxPublic Nat) (dev : GxDevice) (en : '
             'GxPublic Bit) (send : GxInterrupt), MkLaw d i plan v root dev en send) -> QyInstall '
             'd i plan',
             (
                ('seLink gePC', 'seLink (succ gePC)'),
                ('QyInstall d i plan', 'QyInstall d i lrDone'),
             )),
            ('qyBuild', 'QyBuild',
             '(QvAll QhAll QyAdapt : Prop)',
             'QvAll -> And QhAll QyAdapt',
             (
                ('And QhAll', 'And QvAll'),
             )),
        ):
            with self.subTest(proof=proof):
                self.pair('QueryProof', proof, owner, *sites[0], factory=(params, expected),
                          more=sites[1:])

    def test_coherent_cut_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Preserve the terminal history through j, but issue and bill only before j.
        for module, proof, sites in (
            ('Terminal', 'qcEnd', (('SpHistory h f (QcOld', 'SpHistory f h (QcOld'),)),
            ('Move', 'qcMove', (
                ('SpMap u p (atN', 'SpMap p u (atN'), ('SpTick z w (fun', 'SpTick w z (fun'),
                ('SpHistory h f (fun', 'SpHistory f h (fun'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Quorum' + module, proof, 'theorem ' + proof, *sites[0], more=sites[1:])

        # Concrete mismatches unfold the engines past the checker budget. Keep
        # each real consumer and check the operand wiring parametrically too.
        for module, proof, owner, params, expected, sites in (
            ('Book', 'qcLeft', 'QyBook',
             '(QyAt : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic Nat -> '
             'SpConfig -> Nat -> SpHistory -> SpTick -> SpMap -> Prop) (And : Prop -> Prop -> Prop) '
             '(qiRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> forall (A: Type), '
             'Nat -> PrObserve A -> A) (qwRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> '
             'PeLog -> forall (A: Type), Nat -> PrObserve A -> A) (prHistoryOf : PrObserve '
             'SpHistory) (prIssue : PrEngine -> GxPublic Nat -> PrObserve SpTick) (qiRead : GxPublic '
             'Nat -> PrObserve SpMap)',
             'let H := QyAt d i t bill a v root c n; let L := qiRun step a root c drop; let R := '
             'qwRun step a root c drop; And (H (L SpHistory n prHistoryOf) (L SpTick n (prIssue step '
             'root)) (L SpMap n (qiRead root))) (H (R SpHistory n prHistoryOf) (R SpTick n (prIssue '
             'step root)) (R SpMap n (qiRead root)))', (
                 ('L SpHistory n', 'L SpHistory zero'),
                 ('L SpMap n', 'L SpMap zero'))),
            ('Old', 'qcOld', 'QyAt',
             '(And : Prop -> Prop -> Prop) (MkStable : LoView -> SpConfig -> SpConfig -> Prop) '
             '(spRun : SpStep -> Nat -> SpConfig -> SpHistory) (Eq : forall (A: Type), A -> A -> '
             'Prop) (shFinal : SpHistory -> SpConfig) (MkChecked : DdFetch -> SeImage -> SpStep -> '
             'SpStep -> GxPublic Nat -> SpConfig -> Prop) (MnIssue : SpStep -> GvProbe -> LoView -> '
             'GxPublic Nat -> SpConfig -> Prop) (QyFresh : Nat -> SpMap -> SpMap -> Prop) (QyPay : '
             'LoView -> Nat -> SpMap -> SpMap -> Prop)',
             'let x := shFinal h; let r := ocRoot root x; let m := gaRam x; And (Eq SpHistory h '
             '(spRun bill n c)) (And (MkStable v c x) (And (MkChecked d i t bill root x) (And '
             '(MnIssue t a v root x) (And (Eq SpTick z (bill x)) (And (QyFresh r m u) (QyPay v r m '
             'u))))))', (
                 ('spRun bill', 'spRun t'),
                 ('z (bill x)', 'z (t x)'),
                 ('MkStable v c x', 'MkStable v c c'))),
            ('Tick', 'qcTick', 'QcTicks',
             '(Eq : forall (A: Type), A -> A -> Prop) (prIssue : PrEngine -> GxPublic Nat -> '
             'PrObserve SpTick) (qiRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> '
             'forall (A: Type), Nat -> PrObserve A -> A)',
             'forall (k : Nat), Lt k n -> Eq SpTick (qiRun left a root c drop SpTick k (prIssue left '
             'root)) (qiRun right a root c drop SpTick k (prIssue right root))', (
                 ('Lt k n', 'Le k n'),
                 ('prIssue right', 'prIssue left'),
                 ('prIssue left', 'prIssue right'))),
            ('Unpack', 'qcGet', 'QvResult',
             '(QvBoth : PrEngine -> PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat '
             '-> Prop) (QvPass : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> '
             'Prop) (And : Prop -> Prop -> Prop) (mdAsk : DdFetch -> GxPublic Nat -> GxDevice -> '
             '(SpConfig -> Bit) -> GxInterrupt -> GvProbe) (qrCPU : DdFetch -> SxPermit -> GxPublic '
             'Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> PrEngine) (prCPU : DdFetch -> '
             'GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> PrEngine) (QvTick : '
             'PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Prop) '
             '(QvLocked : DdFetch -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
             'SpConfig -> PeLog -> Nat -> Prop) (mdRun : DdFetch -> SxPermit -> GxPublic Nat -> '
             'GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep) (mdGate : LoView -> GxPublic '
             'Nat -> SxPermit) (gvAll : SxPermit)',
             'let a := mdAsk d root dev irq send; let t := mdRun d gvAll root dev irq send; let left '
             ':= qrCPU d (mdGate v root) root dev irq send; let right := prCPU d root dev irq send; '
             'And (QvTick right t a root c drop n) (And (QvPass right a root c drop n) (And '
             '(QvLocked d root dev irq send c drop n) (QvBoth left right a root c drop n)))', (
                 ('QvBoth left right', 'QvBoth right left'),
                 ('QvPass right a root c drop n', 'QvPass right a root c drop zero'))),
            ('Proof', 'qcUntil', 'QcUntil',
             '(QcOld : DdFetch -> SeImage -> SpStep -> SpStep -> LoView -> GxPublic Nat -> SpConfig '
             '-> Nat -> SpHistory -> Prop) (QyAt : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe '
             '-> LoView -> GxPublic Nat -> SpConfig -> Nat -> SpHistory -> SpTick -> SpMap -> Prop) '
             '(And : Prop -> Prop -> Prop) (qiRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig '
             '-> PeLog -> forall (A: Type), Nat -> PrObserve A -> A) (prHistoryOf : PrObserve '
             'SpHistory) (prIssue : PrEngine -> GxPublic Nat -> PrObserve SpTick) (qiRead : GxPublic '
             'Nat -> PrObserve SpMap)',
             'let run := qiRun step a root c drop; let history := run SpHistory n prHistoryOf; And '
             '(QcOld d i t bill v root c n history) (Lt n j -> QyAt d i t bill a v root c n history '
             '(run SpTick n (prIssue step root)) (run SpMap n (qiRead root)))', (
                 ('Lt n j', 'Le n j'),
                 ('SpMap n', 'SpMap j'),
                 ('SpTick n', 'SpTick j'),
                 ('c n history)', 'c j history)'))),
            ('Proof', 'qcCut', 'QcJoint',
             '(QcUntil : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic Nat '
             '-> SpConfig -> Nat -> PrEngine -> PeLog -> Nat -> Prop) (And : Prop -> Prop -> Prop) '
             '(mdAsk : DdFetch -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
             'GvProbe) (qrCPU : DdFetch -> SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) '
             '-> GxInterrupt -> PrEngine) (prCPU : DdFetch -> GxPublic Nat -> GxDevice -> (SpConfig '
             '-> Bit) -> GxInterrupt -> PrEngine) (QvResult : DdFetch -> GxPublic Nat -> GxDevice -> '
             '(SpConfig -> Bit) -> GxInterrupt -> LoView -> SpConfig -> PeLog -> Nat -> Prop) '
             '(QcTicks : PrEngine -> PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat '
             '-> Prop) (mdGate : LoView -> GxPublic Nat -> SxPermit)',
             'let a := mdAsk d root dev irq send; let left := qrCPU d (mdGate v root) root dev irq '
             'send; let right := prCPU d root dev irq send; And (QvResult d root dev irq send v c '
             'drop j) (And (QcTicks left right a root c drop j) (forall (k : Nat), Le k j -> QcUntil '
             'd i s bill a v root c k right drop j))', (
                 ('Le k j', 'Lt k j'),
                 ('c k right', 'c j right'),
                 ('s bill a', 's s a'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Quorum' + module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_coherent_entry(self):
        # OrbitOS requires installed data. Check the certificate, installation
        # adapter and policy join below it. Direct negative conversions unfold
        # the machine past fuel, so pair the real proofs with symbolic wiring.
        (self.work / 'ElfPayload.form').touch()
        off = '(fun (pc : Nat) (a : NList) (r w : SpMap) => no)'
        fixed = '(fun (pc : Nat) (a : NList) (r w : SpMap) => zero)'
        allow = '(fun (b : Nat) => yes)'
        public = 'LoView -> GxPublic Nat -> GxDevice -> GxPublic Bit -> GxInterrupt -> Prop'
        bus = 'GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> '
        engines = (f'(mdAsk : DdFetch -> {bus}GvProbe) '
                   f'(qrCPU : DdFetch -> SxPermit -> {bus}PrEngine) '
                   '(mdGate : LoView -> GxPublic Nat -> SxPermit) ')
        book = 'DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Nat -> PrEngine -> PeLog'
        for module, proof, owner, params, expected, sites in (
            ('QuiverCert', 'qvCert', 'QvCert', '(QvAll QvJoin : Prop)', 'And QvAll QvJoin', (
                ('QvAll QvJoin', 'QvJoin QvAll'), ('QvAll QvJoin', 'QvAll QvAll'))),
            ('QueryProof', 'qyAdapt', 'QyInstall',
             f'(QfAll : DdFetch -> SeImage -> {public}) (QyBoth : DdFetch -> SeImage -> LrActions -> {public})',
             'forall (v : LoView) (root : GxPublic Nat) (dev : GxDevice) (en : GxPublic Bit) (send : GxInterrupt), '
             'And (QfAll d i v root dev en send) (QyBoth d i plan v root dev en send)', (
                 ('i v root', 'i ' + allow + ' root'), ('i v root', 'i v ' + fixed),
                 ('en send) (QyBoth', off + ' send) (QyBoth'),
                 ('plan v root', 'plan ' + allow + ' root'), ('plan v root', 'plan v ' + fixed),
                 ('plan v root dev en', 'plan v root dev ' + off))),
            ('QueryProof', 'qyBoth', 'QyBoth', engines +
             '(gePC : Nat) (seLink : Nat -> SeImage -> SiImage) (GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
             f'(mdRun : DdFetch -> SxPermit -> {bus}SpStep) '
             f'(mdLedger : SiImage -> LrActions -> SxPermit -> {bus}SpStep) '
             '(QhRun : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Prop) '
             f'(QyBook : {book} -> Prop)',
             'let irq := gxPublic Bit en; let p := mdGate v root; let t := mdRun d p root dev irq send; '
             'let bill := mdLedger (seLink gePC i) plan p root dev irq send; let a := mdAsk d root dev irq send; '
             'let step := qrCPU d p root dev irq send; forall (c : SpConfig), GdLoaded gePC (seLink gePC i) c -> '
             'forall (drop : PeLog), And (QhRun step t a root c drop) '
             '(forall (n : Nat), QyBook d i t bill a v root c n step drop)', (
                 ('mdGate v root', 'mdGate ' + allow + ' root'),
                 ('mdRun d p', 'mdRun d gvAll'), ('plan p root', 'plan gvAll root'),
                 ('qrCPU d p', 'qrCPU d gvAll'), ('step t a', 'step bill a'),
                 ('t bill a', 'bill t a'), ('c n step', 'c zero step'))),
            ('QuorumProof', 'qcCut', 'QcJoint', engines +
             f'(prCPU : DdFetch -> {bus}PrEngine) '
             f'(QvResult : DdFetch -> {bus}LoView -> SpConfig -> PeLog -> Nat -> Prop) '
             '(QcTicks : PrEngine -> PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Nat -> Prop) '
             f'(QcUntil : {book} -> Nat -> Prop)',
             'let a := mdAsk d root dev irq send; let left := qrCPU d (mdGate v root) root dev irq send; '
             'let right := prCPU d root dev irq send; And (QvResult d root dev irq send v c drop j) '
             '(And (QcTicks left right a root c drop j) '
             '(forall (k : Nat), Le k j -> QcUntil d i s bill a v root c k right drop j))', (
                 ('(mdGate v root)', 'gvAll'), ('left right a', 'right left a'),
                 ('s bill a', 'bill s a'), ('k right drop', 'k left drop'),
                 ('c k right', 'c j right'), ('right drop j', 'right drop k'))),
        ):
            with self.subTest(proof=proof):
                self.pair(module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_physical_leaf_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Abstract expensive operations only in the wiring witness. pair also
        # checks the concrete instantiation against the original proof slice.
        after = '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig)'
        seat = '(rhSeat : Nat -> Nat -> Nat -> Nat -> SpConfig -> Bit)'
        slot = ('(rhRoot : SpConfig -> Nat) (gaRam : SpConfig -> SpMap) '
                '(rhSlot paWord : Nat -> SpMap -> Nat -> Nat)')
        factories = {
            'rhSeat': (slot,
                       'let m := gaRam c; andB (beq (rhRoot c) key) '
                       '(andB (beq (rhSlot key m p) b) (beq (paWord key m p) y))'),
            'rhMove': ('(kvRegs : SpConfig -> SpMap) (kvPc : SpConfig -> Nat) '
                       '(gaRam : SpConfig -> SpMap) (maRead : Nat -> SpMap -> SpMap) '
                       '(srLoad : SpMap -> Nat -> Nat -> Nat)',
                       'andB (beq (kvRegs c zero) b) (andB (beq (kvRegs e zero) y) '
                       '(andB (beq (kvPc e) (succ (kvPc c))) '
                       '(beq (srLoad (maRead key (gaRam c)) b eight) y)))'),
            'rhLoad': (after + ' ' + seat + ' (rhPC : Nat -> Bit) '
                       '(rhPort : GvProbe -> LoView -> Nat -> SpConfig -> Bit) '
                       '(rhMove : Nat -> Nat -> Nat -> SpConfig -> SpConfig -> Bit)',
                       'andB (rhPC (kvPc c)) (andB (rhPort a v b c) '
                       '(andB (rhSeat key p b y c) (rhMove key b y c (gvAfter s c one))))'),
            'rhSample': (after + ' (rhLoad : SpStep -> GvProbe -> LoView -> Nat -> Nat -> '
                         'Nat -> Nat -> SpConfig -> Bit)',
                         'fun (h : Nat) => rhLoad s a v key p b y (gvAfter s c h)'),
            'rhPage': (slot + ' ' + after + ' ' + seat + ' (ayFlag : Bit -> Nat -> Bit) '
                       '(ksAny : LoView -> Nat -> Bit) '
                       '(kvEvery : SpStep -> SpConfig -> (SpConfig -> Bit) -> Nat -> Bit) '
                       '(rhSample : SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Nat -> '
                       'Nat -> Nat -> LoView)',
                       'let key := rhRoot c; let e := gvAfter s c t; let m := gaRam e; '
                       'let b := rhSlot key m p; let y := paWord key m p; '
                       'andB (ayFlag w y) (andB (ksAny (rhSample s a v c key p b y) t) '
                       '(kvEvery s e (rhSeat key p b y) (succ i)))'),
        }
        for proof, owner, sites in (
            ('rhSite', 'rhPC', (
                ('rhHere no', 'rhHere yes'), ('rhHere yes', 'rhHere no'))),
            ('rhBus', 'rhRequest', (
                ('Bit) no', 'Bit) yes'), ('beq a b', 'beq d b'),
                ('meRead tag k', 'meRead tag d'), ('eight', 'one'))),
            ('rhAddress', 'rhSeat', (
                ('rhRoot c) key', 'rhRoot c) p'), ('rhSlot key m p', 'rhSlot b m p'),
                ('m p) b', 'm p) y'), ('m p) y', 'm p) b'))),
            ('rhValue', 'rhMove', (
                ('kvRegs c zero', 'kvRegs e zero'), ('kvRegs e zero', 'kvRegs c zero'),
                ('succ (kvPc c)', 'kvPc c'), ('gaRam c', 'gaRam e'),
                ('b eight', 'b one'))),
            ('rhIssued', 'rhLoad', (
                ('rhPort a v b', 'rhPort a v p'), ('gvAfter s c one', 'c'),
                ('rhSeat key p', 'rhSeat key b'))),
            ('rhOrigin', 'rhSample', (
                ('gvAfter s c h', 'gvAfter s c (succ h)'),)),
            ('rhEvery', 'kvEvery', (
                ('gvAfter s c i', 'gvAfter s c (succ i)'),)),
            ('rhLaw', 'rhPage', (
                ('ayFlag w y', 'ayFlag w b'), ('b y) t', 'b y) i'),
                ('(succ i)', 'i'), ('kvEvery s e', 'kvEvery s c'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('RhymeProof', proof, owner, *sites[0], factory=factories.get(owner),
                          more=sites[1:])

    def test_physical_call_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, sites in (
            ('Code', 'rjCode', 'rjIsCall', (
                ('no no yes', 'yes no yes'), ('yes', 'no'))),
            ('Site', 'rjDecode', 'rjSite', (
                ('beq x wcPc', 'beq k wcPc'), ('(rjIsCall o)', 'yes'),
                ('=> no', '=> yes'))),
            ('Stack', 'rjTop', 'rjHead', (
                ('Bit) no', 'Bit) yes'), ('beq a j', 'beq a (succ j)'),
                ('beq a j', 'rest'))),
            ('Proof', 'rjApply', 'rjLink', (
                ('succ pc', 'pc'), ('rjStack c', 'rjStack x'),
                ('kvPc e', 'kvPc c'), ('rjOpen e', 'rjOpen c'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Ridge' + module, proof, owner, *sites[0], more=sites[1:])

    def test_physical_call_wiring(self):
        (self.work / 'ElfPayload.form').touch()
        # Concrete mismatches unfold the machine to exhaustion. Check the
        # original and factored closures before changing one operand at a time.
        both = '(andB : Bit -> Bit -> Bit) '
        after = '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
        for module, proof, owner, params, expected, sites in (
            ('Done', 'rjEnd', 'rjDone',
             both + '(kvEntry : SpMap -> SpConfig -> Bit) (siIp : Nat -> SiImage -> SpMap) (gePC : Nat) '
             '(rjView : SpConfig -> SpConfig) (kvText : SiImage -> SpConfig -> SpConfig -> Bit) '
             '(rjReady : SpConfig -> Bit) (kvEvery : SpStep -> SpConfig -> (SpConfig -> Bit) -> Nat -> Bit) '
             '(kvExit : SpStep -> SpConfig -> Nat -> Bit)',
             'andB (kvEntry (siIp gePC l) (rjView c)) (andB (kvText l boot c) '
             '(andB (kvEvery s c rjReady t) (kvExit s c t)))', (
                ('rjReady t', 'rjReady (succ t)'), ('kvEvery s c', 'kvEvery s boot'),
                ('kvExit s c', 'kvExit s boot'))),
            ('Span', 'rjSpan', 'rjSide',
             both + '(ksCover : SpConfig -> Bit -> Nat -> Nat -> Bit) (kvAll : (Nat -> Bit) -> Nat -> Bit) '
             '(rhPage : SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Nat -> Bit -> Nat -> Bit) '
             '(aiBase : Nat -> Nat) (add : Nat -> Nat -> Nat)',
             'andB (ksCover c dir d k) (kvAll (fun (z : Nat) => rhPage s a v c t i '
             '(ryWrite (kvRegs c)) (aiBase (add d z))) k)', (
                ('c dir d k', 'c (notB dir) d k'), ('add d z', 'add d k'),
                ('z))) k', 'z))) d'), ('t i w', 'i t w'))),
            ('Clock', 'rjTimes', 'ksAge',
             after + '(qzIn : SpConfig -> Bit) (vsScan : SpStep -> (SpConfig -> Bit) -> Nat -> SpConfig -> Nat) '
             '(natSub : Nat -> Nat -> Nat)',
             'vsScan s qzIn (natSub h n) (gvAfter s boot n)', (
                ('natSub h n', 'natSub n h'), ('boot n)', 'boot h)'))),
            ('Proof', 'rjReflect', 'rjStamp',
             both + after + '(rjLink : SiImage -> SpConfig -> SpConfig -> SpConfig -> Bit) '
             '(rjDone : SiImage -> SpStep -> SpConfig -> SpConfig -> Nat -> Bit) '
             '(rjSide : SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Nat -> Bit -> Nat -> Nat -> Bit)',
             'andB (rjLink l x c (gvAfter s c t)) (andB (rjDone l s boot c t) (rjSide s a v c t i dir d k))', (
                ('gvAfter s c t', 'gvAfter s c i'), ('boot c t', 'boot x t'),
                ('dir d k', 'dir k d'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Ridge' + module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_physical_search(self):
        (self.work / 'ElfPayload.form').touch()
        # Concrete mismatches unfold the machine until fuel runs out. Check
        # operand wiring symbolically, then instantiate it in the real proof.
        after = '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
        stamp = ('SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> SpConfig -> '
                 'SpConfig -> Nat -> Nat -> Bit -> Nat -> Nat -> ')
        args = 'SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit -> Nat -> Nat -> '
        trial = '(yaTry : ' + args + 'Nat -> Bit) '
        call = '(YaCall : ' + args + 'Nat -> Nat -> Nat -> Prop)'
        wires = {
            'yaTry': (after + '(rjStamp : ' + stamp + 'Bit) (andB : Bit -> Bit -> Bit) '
                      '(avTest : Nat -> Nat -> Bit) (ksAge : SpStep -> SpConfig -> Nat -> Nat -> Nat) '
                      '(natSub : Nat -> Nat -> Nat)',
                      'let m := succ n; let t := ksAge s boot h m; let i := natSub (natSub h m) t; '
                      'andB (avTest m h) (rjStamp l s a v boot (gvAfter s boot n) '
                      '(gvAfter s boot (succ n)) t i dir d k)'),
            'YaCall': (after + '(RjStamp : ' + stamp + 'Prop) (And : Prop -> Prop -> Prop) '
                       '(Lt Le : Nat -> Nat -> Prop) (add : Nat -> Nat -> Nat)',
                       'And (Lt (succ n) h) (And (Eq Nat h (add (add i t) (succ n))) '
                       '(RjStamp l s a v boot (gvAfter s boot n) (gvAfter s boot (succ n)) t i dir d k))'),
            'YaSeen': ('(KsLast : (Nat -> Bit) -> Nat -> Nat -> Prop) ' + trial + call,
                       'forall (P : Prop), (forall (n t i : Nat), KsLast (yaTry l s a v boot h dir d k) h n -> '
                       'YaCall l s a v boot h dir d k n t i -> P) -> P'),
            'YaOver': (call, 'forall (n t i : Nat), YaCall l s a v boot h dir d k n t i -> Falsity'),
        }
        for module, proof, owner, sites in (
            ('YardBack', 'yaAt', 'yaTry', (
                ('avTest m h', 'avTest n h'), ('avTest m h', 'avTest m (succ h)'),
                ('ksAge s boot h m', 'ksAge s boot h n'),
                ('natSub h m', 'natSub h n'), ('h m) t', 'h m) (succ t)'),
                ('boot n)', 'boot (succ n))'), ('boot (succ n)', 'boot n'),
                ('t i dir', 'i t dir'))),
            ('YardPoint', 'yaPoint', 'YaCall', (
                ('Lt (succ n) h', 'Le (succ n) h'), ('Lt (succ n) h', 'Lt n h'),
                ('i t) (succ n)', 'i t) n'), ('add i t', 'add i i'),
                ('boot n)', 'boot (succ n))'), ('boot (succ n)', 'boot n'),
                ('t i dir', 't (succ i) dir'))),
            ('YardFound', 'yaFound', 'YaSeen', (
                ('h n ->', 'h (succ n) ->'), ('h n ->', '(succ h) n ->'),
                ('n t i ->', 'n i t ->'))),
            ('YardProof', 'yaLaw', 'YaOver', (
                ('n t i ->', '(succ n) t i ->'), ('n t i ->', 'n t (succ i) ->'))),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, *sites[0], factory=wires[owner], more=sites[1:])

    def test_physical_offset_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Mutate one operand in the actual proof body, retaining its contract.
        for module, proof, sites in (
            ('Seat', 'ybHere', (
                ('live i', 'live t'),
                ('gvAfter s e i', 'gvAfter s e t'),
                ('le_refl i', 'le_refl t'))),
            ('Word', 'ybWord', (
                ('here (Eq Nat (u p) y)', 'here (Eq Nat (u p) b)'),
                ('here (Eq Nat (u p) y)', 'here (Eq Nat (u b) y)'))),
            ('Route', 'ybRoute', (
                ('Nat z y f word', 'Nat y z f word'),
                ('Nat z y f word', 'Nat z z f word'),
                ('Nat Bit z y', 'Nat Bit y z'))),
            ('Permit', 'ybPermit', (
                ('kjFlag allow dir', 'kjFlag allow allow'),
                ('kjFlag allow dir', 'kjFlag dir allow'))),
            ('Extent', 'ybInside', (
                ('kjWhole (r four) (r three)', 'kjWhole (r three) (r four)'),
                ('fit) j lt', 'fit) d lt'))),
            ('Proof', 'ybLoad', (
                ('ybHere s a v c t i', 'ybHere s a v c i t'),
                ('ybPermit s a v c t i allow dir', 'ybPermit s a v c t i dir allow'),
                ('ybPermit s a v c t i allow dir', 'ybPermit s a v c t i allow allow'))),
            ('Proof', 'ybSpan', (
                ('ybInside c dir d k', 'ybInside c dir k d'),
                ('side) j lt', 'side) k lt'),
                ('side j lt', 'side d lt'))),
            ('Proof', 'ybLatest', (
                ('hit P (fun', 'hit (Holds dir) (fun'),)),
        ):
            with self.subTest(proof=proof):
                self.pair('Yarn' + module, proof, 'theorem ' + proof, *sites[0], more=sites[1:])

    def test_physical_sides(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, reject, sites in (
            ('Pair', 'ycPair', 'ycpSplit', (
                ('no src', 'yes src'), ('yes dst', 'yes src'),
                ('meRead t k', 'meRead t zero'), ('meWrite t k', 'meRead t k'))),
            ('Fault', 'ycFault', 'yfSplit', (
                ('no src', 'no dst'), ('yes dst', 'no dst'),
                ('meRead t k', 'meWrite t k'), ('meWrite t k', 'meWrite t zero'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Yoke' + module, proof, 'gxPass', *sites[0], more=sites[1:], reject=reject)

        # Concrete operand mismatches exhaust conversion. Check each complete
        # proof before and after lifting, then distinguish operands at yqWire.
        context = 'SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> '
        after = '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
        guard = after + f'(ycGuard : {context}SxPermit) '
        test = (after + f'(ycPass : {context}GvAsk -> Bit)',
                'ycPass l s a v boot h (a (gvAfter s boot h))')
        for module, proof, owner, factory, sites in (
            # A straddle needs the full physical grant and a user search.
            ('Nonempty', 'ycTake', 'ycGuard', (
                '(andB : Bit -> Bit -> Bit) (mdGate : LoView -> GxPublic Nat -> SxPermit) '
                f'(knTouch : Nat -> Nat -> Bit) (yaSeek : {context}Bit -> Nat -> Nat -> Bit) '
                '(pick : forall (T: Type), Bit -> T -> T -> T)',
                'fun (x : SpConfig) (dir : Bit) (d k : Nat) => andB (mdGate v kvRoot x dir d k) '
                '(pick Bit (knTouch d k) (yaSeek l s a v boot h dir d k) yes)'), (
                ('x dir d k', 'x dir d d'), ('knTouch d k', 'knTouch d one'),
                ('h dir d k', 'h dir k d'), ('x dir d k', 'x (notB dir) d k'))),
            ('Pass', 'ycPaid', 'YcPaid', (
                after + '(QyPay : LoView -> Nat -> SpMap -> SpMap -> Prop) (gaRam : SpConfig -> SpMap)',
                'QyPay v (rhRoot (gvAfter s boot h)) (gaRam (gvAfter s boot h)) u'), (('gaRam x', 'u'),)),
            ('Link', 'ycOld', 'ycPass', (
                guard + '(gvPass : SxPermit -> SpConfig -> GvAsk -> Bit)',
                'gvPass (ycGuard l s a v boot h) (gvAfter s boot h) q'), (
                ('gvAfter s boot h', 'boot'), ('v boot h)', 'v boot zero)'))),
            ('Loss', 'ycLoss', 'gxCan', (
                '(isZero : Nat -> Bit)', 'pick Bit (isZero n) yes (p c w a n)'), (
                ('isZero n', 'isZero a'), ('n) yes', 'n) no'))),
            ('Proof', 'ycReady', 'ycTest', test, (('gvAfter s boot h', 'boot'),)),
            ('Proof', 'ycLost', 'ycTest', test, (('boot h (a', 'boot zero (a'),)),
            ('Use', 'ycHit', 'KnHit', (
                '(Lt : Nat -> Nat -> Prop) (KnUser : Nat -> Prop) (add : Nat -> Nat -> Nat)',
                'forall (P : Prop), (forall (i : Nat), Lt i k -> KnUser (add a i) -> P) -> P'), (
                ('add a i', 'add a zero'), ('Lt i k', 'Lt i a'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Yoke' + module, proof, owner, *sites[0], factory, more=sites[1:])

    def test_physical_replay_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, sites in (
            ('YewBridge', 'ydLink', 'GvAt', (
                ('GvStopped c paid', 'GvStopped c free'),
                ('Same test no', 'Same test yes'))),
            ('YewIdle', 'ydIdle', 'ydAppend', (
                ('prAppend r', 'prAppend (spEnd (shFinal r))'),)),
            ('YewCouple', 'ydSame', 'ydRun', (
                ('roll k', 'roll (succ k)'), ('roll k', 'roll zero'),
                ('(roll k) r', '(roll k) (spEnd c)'))),
            ('YewCouple', 'ydSame', 'YdAt', (
                ('test k', 'test (succ k)'), ('roll k x', 'roll k c'))),
            ('YewStop', 'ydStop', 'GvStopped', (
                ('GvAbort c d', 'GvAbort d c'), ('GvAbort c d', 'GvAbort d d'))),
            ('YewStop', 'ydStop', 'prAppend', (('(spEnd y)', '(spEnd x)'),)),
            ('YewSticky', 'ydStay', 'ydRun', (
                ('roll k', 'roll (succ k)'), ('(roll k) r', '(roll k) (spEnd c)'))),
            ('YewProof', 'ydEnd', 'YdEnd', (
                ('(succ k)', 'k'), ('roll k x', 'roll k c'),
                ('ydRun roll c n', 'ydRun roll c (succ n)'))),
            ('YewProof', 'ydCut', 'YdCut', (
                ('Le h k', 'Le h n'), ('YdSame roll s c h', 'YdSame roll s c n'),
                ('YdEnd roll s c k', 'YdEnd roll s c n'))),
            ('PrismAppend', 'prAppendEq', 'prAppend', (
                ('spMore x b', 'spMore y b'), ('a k (spEnd y)', 'a zero (spEnd y)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], more=sites[1:])

        # Comparing concrete machine steps at different clocks exhausts fuel.
        # Check the same wiring symbolically, retaining each real consumer.
        self.pair('YewActive', 'ydLive', 'YdLive', 'roll k', 'roll (succ k)', factory=(
            '(GcActive : SpStep -> Prop)', 'forall (k : Nat), GcActive (roll k)'))
        self.pair('YewProof', 'ydPoint', 'YdAt', 'roll k x', 'roll (succ k) x',
                  more=(('gvAfter s c k', 'gvAfter s c zero'),), factory=(
                      '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
                      '(GvAt : SpConfig -> Bit -> SpTick -> SpTick -> Prop)',
                      'let x := gvAfter s c k; GvAt x (test k) (roll k x) (s x)'))

    def test_physical_writer(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('YearProof', 'yeWriter', 'theorem yeWriter',
                  'give t src dst k x j', 'give t dst src k x j')
        self.pair('YearChange', 'yeChange', 'theorem yeChange', 'ocAdvance s c h', 'ocAdvance s c p')
        self.pair('YearWinner', 'yeFinal', 'theorem yeFinal', 'distinct i after', 'distinct j after',
                  more=(('agree j bound', 'agree n bound'),))
        self.pair('YearGrant', 'yePaid', 'YeDelta', 'succ h', 'h', more=(('c h) p', 'c h) h'),))
        self.pair('YearPlace', 'yeLoc', 'PbSpan', 'Lt i n', 'Lt i a')
        self.pair('YearBus', 'yeClean', 'gxPass', 'yes dst', 'no dst',
                  more=(('meWrite t k', 'meRead t k'),), reject='yecRight')

        # Concrete mismatches here exhaust conversion. Check the full proof
        # with the original operations, then distinguish arguments at yqWire.
        store = ('(srStore : SpMap -> Nat -> Nat -> Nat -> SpMap) (maRead : Nat -> SpMap -> SpMap)',
                 'srStore (maRead r m) b n x')
        for module, proof, owner, factory, sites in (
            ('Proof', 'yeBits', 'mnAfter', store, (
                ('m) b n x', 'm) b x n'), ('m) b n x', 'm) b n b'))),
            ('Write', 'yeWhole', 'mnAfter', store, (
                ('m) b n x', 'm) n b x'), ('maRead r m', 'maRead b m'))),
            ('Proof', 'yeCause', 'yaSeek', (
                '(ksAny : (Nat -> Bit) -> Nat -> Bit) '
                '(yaTry : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit -> Nat -> Nat -> Nat -> Bit)',
                'ksAny (yaTry l s a v boot h dir d k) h'), (
                ('dir d k)', 'dir k d)'), ('k) h', 'k) k'))),
            ('Point', 'yePoint', 'YeActive', (
                '(MbPair : LoView -> Nat -> SpMap -> GvAsk -> Prop) '
                '(PbClean : Nat -> SpMap -> SpMap -> GvAsk -> Prop)',
                'And (MbPair v r m q) (PbClean r m u q)'), (
                ('PbClean r m u', 'PbClean r u m'), ('MbPair v r m', 'MbPair v r u'))),
            ('Proof', 'yeLock', 'maPay', (
                '(andB orB : Bit -> Bit -> Bit) (maKernel : Bit -> Nat -> Nat -> Bit) '
                '(abCheck : Ao -> Bit -> Nat -> Nat -> Bit) (gmQuery : Nat -> AvMem -> Ao) '
                '(maTable : LoView -> SpMap -> AvMem) (lguardSpan : LoView -> Nat -> Nat -> Bit) '
                '(maPublic : LoView -> Nat -> SpMap -> LoView)',
                'andB (orB (maKernel w a n) (abCheck (gmQuery r (maTable v m)) w a n)) '
                '(lguardSpan (maPublic v r m) a n)'), (
                ('maKernel w a n', 'maKernel w n a'), ('m)) w a n', 'm)) w n a'),
                ('m) a n', 'm) a a'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Year' + module, proof, owner, *sites[0], factory, more=sites[1:])

    def test_physical_authority_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Keep the real consumers in the closure. Abstract only operands whose
        # concrete mismatches otherwise exhaust conversion in the checker.
        wires = {
            'YeBits': (
                '(MaGrant : LoView -> Nat -> SpMap -> Bit -> Nat -> Prop) (pbBit : SpMap -> '
                'Bit -> Nat -> Bit) (mbScatter : SpMap -> SpMap -> SpMap -> Nat -> Nat -> '
                'SpMap) (mnAfter : Nat -> SpMap -> Nat -> Nat -> Nat -> SpMap) '
                '(add : Nat -> Nat -> Nat) (pbLoc : SpMap -> SpMap) (MbFinal : SpMap -> Nat -> '
                'Nat -> Nat -> Prop)',
                'let z := add dst j; And (MaGrant v r m yes z) (And (Holds (pbBit u yes z)) '
                '(And (Eq Nat (pbLoc u z) p) (And (MbFinal (pbLoc u) dst n j) (Eq SpMap post '
                '(mbScatter (pbLoc u) m (mnAfter r m dst n x) dst n)))))'),
            'YgEither': (
                '(ycTest : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit) '
                '(YgNeed YgGap : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> '
                'Nat -> Prop)',
                'Or (YgNeed l s a v boot h p) (And (YgGap l s a v boot h p) (Same (ycTest l s a '
                'v boot h) no))'),
            'YgMissing': (
                '(adRegion : Nat -> Bit) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
                '(rhRoot : SpConfig -> Nat) (gaRam : SpConfig -> SpMap) (maReal : Nat -> SpMap '
                '-> SpMap) '
                '(yaSeek : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit -> '
                'Nat -> Nat -> Bit) (YaOver : SiImage -> SpStep -> GvProbe -> LoView -> '
                'SpConfig -> Nat -> Bit -> Nat -> Nat -> Prop) (Same : Bit -> Bit -> Prop)',
                'let c := gvAfter s boot h; And (Holds (adRegion z)) (And (Eq Nat (maReal '
                '(rhRoot c) (gaRam c) z) p) (And (Same (yaSeek l s a v boot h yes dst k) no) '
                '(YaOver l s a v boot h yes dst k)))'),
            'ygReturn': (
                '(aiBase : Nat -> Nat) '
                '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (rhRoot : SpConfig -> Nat) '
                '(gaRam : SpConfig -> SpMap) (paWord : Nat -> SpMap -> Nat -> Nat) (ybLoc : Nat '
                '-> Nat -> Nat)',
                'let c := gvAfter s boot (succ n); let m := gaRam (gvAfter s c t); ybLoc '
                '(paWord (rhRoot c) m (aiBase z)) z'),
            'YgTicket': (
                '(YaCall : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit -> '
                'Nat -> Nat -> Nat -> Nat -> Nat -> Prop) (ygReturn : SpStep -> SpConfig -> Nat '
                '-> Nat -> Nat -> Nat)',
                'forall (P : Prop), (forall (n t i : Nat), YaCall l s a v boot h yes dst k n t '
                'i -> Eq Nat (ygReturn s boot n t z) p -> P) -> P'),
            'YgPath': (
                '(adRegion : Nat -> Bit) '
                '(maFlat : Nat -> Nat) (YgTicket : SiImage -> SpStep -> GvProbe -> LoView -> '
                'SpConfig -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop)',
                'Or (And (Same (adRegion z) no) (Eq Nat (maFlat z) p)) (And (Holds (adRegion '
                'z)) (YgTicket l s a v boot h dst k z p))'),
            'YgGap': (
                '(YgAddress : SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Nat -> (Nat -> '
                'Nat -> Nat -> Nat -> Prop) -> Prop) (YgMissing : SiImage -> SpStep -> GvProbe '
                '-> LoView -> SpConfig -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop)',
                'YgAddress s a v boot h p (YgMissing l s a v boot h)'),
            'YgNeed': (
                '(YgAddress : SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Nat -> (Nat -> '
                'Nat -> Nat -> Nat -> Prop) -> Prop) (YgPath : SiImage -> SpStep -> GvProbe -> '
                'LoView -> SpConfig -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop)',
                'YgAddress s a v boot h p (YgPath l s a v boot h)'),
        }
        for proof, owner, sites in (
            ('ygCell', 'YeBits', (
                ('add dst j', 'add dst n'), ('pbLoc u z', 'pbLoc m z'),
                ('dst n j', 'dst n x'))),
            ('ygAway', 'YgAddress', (
                ('why dst', 'why src'), ('j) p -> P', 'j) dst -> P'))),
            ('ygOnly', 'YgEither', (
                ('h p) (And', 'h h) (And'), ('h p) (Same', 'h h) (Same'))),
            ('ygMiss', 'YgMissing', (
                ('yes dst k) no', 'yes dst k) yes'),
                ('yes dst k)))', 'yes k dst)))'))),
            ('ygTicket', 'ygReturn', (
                ('succ n', 'n'), ('s c t', 's boot t'))),
            ('ygCurrent', 'YgTicket', (
                ('k n t i', 'k n i t'), ('n t z) p', 'n t z) z'))),
            ('ygPlace', 'YgPath', (
                ('maFlat z', 'maFlat dst'), ('h dst k z p', 'h dst k z dst'))),
            ('ygSee', 'YgGap', (
                ('h p (YgMissing', 'h h (YgMissing'),
                ('v boot h)', 'v boot p)'))),
            ('ygSource', 'YgNeed', (
                ('h p (YgPath', 'h h (YgPath'), ('v boot h)', 'v boot p)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('YachtProof', proof, owner, *sites[0], more=sites[1:],
                          factory=wires.get(owner))

    def test_physical_interval_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Keep each statement fixed and misroute one operand in its witness.
        for module, proof, first, second in (
            ('Block', 'yhBlock', ('deny j lo', 'deny i lo'), ('rule j c', 'rule n c')),
            ('Last', 'yhLast', ('give j w', 'give i w'), ('get j (', 'get n (')),
            ('Visible', 'yhVisible', ('pair (Holds (v p))', 'pair (Holds (v h))'),
             ('path (Holds (v p))', 'path (Holds (v h))')),
            ('Admit', 'yhTicket', ('visible : Holds (v p)', 'visible : Holds (u h p)'),
             ('rest : And (Holds (v p))', 'rest : And (Holds (v (u h)))')),
            ('After', 'yhAfter', ('stay (succ h) le', 'stay h le'), ('same k (le_refl k)', 'same h (le_refl k)')),
            ('Open', 'yhBefore', ('ok h lt', 'ok k lt'), ('agree (succ h) lt', 'agree h lt')),
            ('Proof', 'yhNeed', ('issues h p', 'issues k p'), ('issues h p', 'issues h k')),
            ('Proof', 'yhPath', ('issues h p', 'issues p h'),
             ('let V := Holds (v p)', 'let V := Holds (v h)')),
            ('Proof', 'yhCross', ('yhBefore roll s c b n k', 'yhBefore roll s c b k n'),
             ('yhAfter roll s c b n k', 'yhAfter roll s c b n h')),
            ('Proof', 'yhSafety', ('yhTicket l s a v boot h u p', 'yhTicket l s a v boot h (u h) p'),
             ('yhVisible l s a v', 'yhVisible l s a (u h)')),
        ):
            with self.subTest(proof=proof):
                self.pair('Yardarm' + module, proof, 'theorem ' + proof, *first, more=(second,))

    def test_physical_policies(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct mismatches exhaust conversion on the expanded controller.
        # Recheck each complete proof at the real operations, then reject
        # operand changes at yqWire with the costly operations abstracted.
        history = '(spRun : SpStep -> Nat -> SpConfig -> SpHistory) '
        policy = 'DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> '
        observe = ('(yjRead : YjTrace -> Nat -> SpMap) (yjHistory : YjTrace -> Nat -> SpHistory) '
                   '(yjIssue : PrEngine -> YjTrace -> Nat -> SpTick) ')
        factories = {
            'YjPair': (
                '(qiRun qwRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> YjTrace) '
                f'(YjFacts : {policy}SpConfig -> PrEngine -> YjTrace -> Prop)',
                'let view := YjFacts d i s bill a v c step; '
                'And (view (qiRun step a kvRoot c drop)) (view (qwRun step a kvRoot c drop))'),
            'YjActual': (
                history + '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig)',
                'let x := gvAfter s c h; And (Eq SpHistory r (spRun s h c)) '
                '(And (Eq SpHistory r (spRun bill h c)) (And (Eq SpTick z (s x)) (Eq SpTick z (bill x))))'),
            'YjInput': (
                '(QhRun : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> Prop) '
                f'(QyBook : {policy}GxPublic Nat -> SpConfig -> Nat -> PrEngine -> PeLog -> Prop)',
                'And (QhRun step s a kvRoot c drop) '
                '(forall (h : Nat), QyBook d i s bill a v kvRoot c h step drop)'),
            'YjSide': (
                observe + history + f'(QyAt : {policy}GxPublic Nat -> SpConfig -> Nat -> SpHistory -> SpTick -> SpMap -> Prop)',
                'And (Eq SpHistory (yjHistory run h) (spRun s h c)) '
                '(QyAt d i s bill a v kvRoot c h (yjHistory run h) (yjIssue step run h) (yjRead run h))'),
            'YjOne': (
                observe + '(YjActual : SpStep -> SpStep -> SpConfig -> Nat -> SpHistory -> SpTick -> Prop) '
                f'(YjState : {policy}SpConfig -> Nat -> SpMap -> Prop)',
                'And (YjActual s bill c h (yjHistory run h) (yjIssue step run h)) '
                '(YjState d i s bill a v c h (yjRead run h))'),
            'YjState': (
                '(MkChecked : DdFetch -> SeImage -> SpStep -> SpStep -> GxPublic Nat -> SpConfig -> Prop) '
                '(MnIssue : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Prop) '
                '(YcFresh : SpStep -> SpConfig -> Nat -> SpMap -> Prop) '
                '(YcPaid : SpStep -> LoView -> SpConfig -> Nat -> SpMap -> Prop)',
                'let x := gvAfter s c h; And (MkChecked d i s bill kvRoot x) '
                '(And (MnIssue s a v kvRoot x) (And (YcFresh s c h u) (YcPaid s v c h u)))'),
            'QyAt': (
                history + '(shFinal : SpHistory -> SpConfig) '
                '(MkStable : LoView -> SpConfig -> SpConfig -> Prop) '
                '(MkChecked : DdFetch -> SeImage -> SpStep -> SpStep -> GxPublic Nat -> SpConfig -> Prop) '
                '(MnIssue : SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Prop) '
                '(QyFresh : Nat -> SpMap -> SpMap -> Prop) (QyPay : LoView -> Nat -> SpMap -> SpMap -> Prop)',
                'let x := shFinal h; let r := ocRoot root x; let m := gaRam x; '
                'And (Eq SpHistory h (spRun bill n c)) (And (MkStable v c x) '
                '(And (MkChecked d i t bill root x) (And (MnIssue t a v root x) '
                '(And (Eq SpTick z (bill x)) (And (QyFresh r m u) (QyPay v r m u))))))'),
        }
        for module, proof, owner, sites in (
            ('Proof', 'yjBoth', 'YjPair', (
                ('qiRun step', 'qwRun step'), ('qwRun step', 'qiRun step'))),
            ('Proof', 'yjOne', 'YjActual', (
                ('spRun bill h', 'spRun s h'), ('spRun s h', 'spRun bill h'),
                ('z (s x)', 'z (bill x)'), ('z (bill x)', 'z (s x)'))),
            ('Left', 'yjFast', 'YjInput', (
                ('QhRun step s', 'QhRun step bill'), ('kvRoot c h step', 'kvRoot c (succ h) step'))),
            ('Right', 'yjSlow', 'YjSide', (
                ('spRun s h', 'spRun bill h'), ('yjRead run h', 'yjRead run (succ h)'))),
            ('Snap', 'yjReadAt', 'YjOne', (
                ('yjRead run h', 'yjRead run (succ h)'), ('a v c h', 'a v c (succ h)'))),
            ('Check', 'yjCheck', 'YjOne', (
                ('yjHistory run h', 'yjHistory run (succ h)'),
                ('yjIssue step run h', 'yjIssue step run (succ h)'))),
            ('Lift', 'yjLift', 'YjSide', (
                ('yjHistory run h) (spRun', 'yjHistory run (succ h)) (spRun'),
                ('yjIssue step run h', 'yjIssue step run (succ h)'))),
            ('State', 'yjState', 'YjState', (
                ('MkChecked d i s bill', 'MkChecked d i bill s'), ('MnIssue s', 'MnIssue bill'),
                ('YcFresh s c h', 'YcFresh s c (succ h)'), ('YcPaid s v c h', 'YcPaid s v c (succ h)'))),
            ('Meter', 'yjMeter', 'QyAt', (
                ('spRun bill n', 'spRun t n'), ('(bill x)', '(t x)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Yonder' + module, proof, owner, *sites[0], factory=factories[owner], more=sites[1:])

    def test_physical_link_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, sites in (
            ('Places', 'ypAt', 'YkLoad', (
                ('zero ib70', 'ib70 ib70'), ('zero ib70', 'zero zero'))),
            ('Places', 'ykSites', 'theorem ykSites', (
                ('ib0d) (seBytes rnOp7923)', 'ib0c) (seBytes rnOp7923)'),
                ('ib23) (seBytes rfOp7964)', 'ib22) (seBytes rfOp7964)'))),
            ('Here', 'ykMove', 'theorem ykMove', (
                ('x y P e p', 'y x P e p'),)),
            ('Here', 'ykAt', 'theorem ykAt', (
                ('ykMove x y', 'ykMove y x'),
                ('ykMove x y', 'ykMove c y'))),
            ('Site', 'ykCall', 'theorem ykCall', (
                ('at n x', 'at t x'), ('at n x', 'at n y'),
                ('at n x', 'at h x'))),
            ('Read', 'ykRead', 'theorem ykRead', (
                ('k r lt', 'k t lt'), ('(succ n) r (refl', '(succ n) t (refl'),
                ('sites (kvPc x)', 'sites (kvPc c)'))),
            ('Exit', 'ykEnd', 'ykExit', (
                ('c (succ n)', 'c n'), ('c (succ n)', 'c (succ t)'),
                (')) t', ')) (succ t)'))),
            ('Facts', 'ykCover', 'theorem ykCover', (
                ('c h u p', 'c h p u'), ('c h u p', 'c h u h'))),
            ('Allow', 'ykSpan', 'theorem ykSpan', (
                ('run h (facts h)', 'h run (facts h)'),
                ('c h u\n', 'c u h\n'))),
        ):
            with self.subTest(owner=owner):
                self.pair('Yoke' + module, proof, owner, *sites[0], more=sites[1:])

    def test_physical_byte_origin(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct mismatches unfold the complete machine to budget exhaustion.
        # Check each original consumer again at the concrete specialization.
        trace = ('DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> '
                 'SpConfig -> PrEngine -> YjTrace -> Nat -> ')
        after = '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
        link = '(seLink : Nat -> SeImage -> SiImage) (gePC : Nat) '
        symbolic = {
            'ygReturn': after + '(ybLoc : Nat -> Nat -> Nat) (paWord : Nat -> SpMap -> Nat -> Nat) '
                        '(aiBase : Nat -> Nat) (rhRoot : SpConfig -> Nat) (gaRam : SpConfig -> SpMap)',
            'YmStamp': link + '(YkCall : DdFetch -> SeImage -> SpStep -> SpStep -> SpConfig -> PrEngine -> YjTrace -> Nat -> Prop) '
                       f'(YmAll : {trace}Bit -> Nat -> Nat -> Nat -> Nat -> Prop) '
                       '(YkHere : DdFetch -> SeImage -> SpStep -> SpStep -> SpConfig -> PrEngine -> '
                       'YjTrace -> Nat -> SpConfig -> Prop) (ykExit : SpStep -> SpConfig -> Nat -> Nat -> SpConfig) '
                       '(YaCall : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit -> '
                       'Nat -> Nat -> Nat -> Nat -> Nat -> Prop)',
            'YmLatest': link + '(yaTry : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit -> '
                        'Nat -> Nat -> Nat -> Bit) (KsLast : (Nat -> Bit) -> Nat -> Nat -> Prop) '
                        f'(YmStamp : {trace}Bit -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop)',
            'YmPositive': after + f'(YmPair : {trace}GvAsk -> Prop)',
            'meRead': '(meDataRead : MeTag -> Nat -> Nat) (mePop : MeTag -> Nat -> Nat)',
            'meWrite': '(meDataWrite : MeTag -> Nat -> Nat) (mePush : MeTag -> Nat -> Nat)',
            'YmByte': after + '(ykExit : SpStep -> SpConfig -> Nat -> Nat -> SpConfig) '
                      '(gaRam : SpConfig -> SpMap) (rhRoot : SpConfig -> Nat) '
                      '(RhSeat : Nat -> Nat -> Nat -> Nat -> SpConfig -> Prop) '
                      '(aiBase : Nat -> Nat) (rhSlot : Nat -> SpMap -> Nat -> Nat) '
                      '(paWord : Nat -> SpMap -> Nat -> Nat) (yjRead : YjTrace -> Nat -> SpMap) '
                      f'(YkRead : {trace}Nat -> Nat -> Nat -> Nat -> Nat -> Prop) '
                      '(YbRoute : SpMap -> Bit -> Nat -> Nat -> SpConfig -> Prop)',
            'YmAll': f'(adRegion : Nat -> Bit) (Lt : Nat -> Nat -> Prop) (YmByte : {trace}Bit -> Nat -> Nat -> Nat -> Prop)',
            'YmSide': link + f'(YmLatest : {trace}Bit -> Nat -> Nat -> Prop) '
                      '(KnHit : Nat -> Nat -> Prop) (yjRead : YjTrace -> Nat -> SpMap) '
                      '(YcSide : SiImage -> SpStep -> GvProbe -> LoView -> SpConfig -> Nat -> Bit -> '
                      'Nat -> Nat -> SpMap -> Prop)',
        }
        expected = {
            'ygReturn': (
                'let c := gvAfter s boot (succ n); let m := gaRam (gvAfter s c t); ybLoc (paWord '
                '(rhRoot c) m (aiBase z)) z'),
            'YmStamp': (
                'let l := seLink gePC i; And (YaCall l s a v c h dir dst k n t r) (And (YkCall d i '
                's bill c step run n) (And (YkHere d i s bill c step run (add t (succ n)) (ykExit '
                's c n t)) (YmAll d i s bill a v c step run h dir dst k n t)))'),
            'YmLatest': (
                'let search := yaTry (seLink gePC i) s a v c h dir dst k; forall (P : Prop), '
                '(forall (n t r : Nat), KsLast search h n -> YmStamp d i s bill a v c step run h '
                'dir dst k n t r -> P) -> P'),
            'YmPositive': (
                'forall (h : Nat), Holds (ycTest (seLink gePC i) s a v c h) -> YmPair d i s bill a '
                'v c step run h (a (gvAfter s c h))'),
            'meRead': (
                'add (meDataRead t k) (mePop t k)'),
            'meWrite': (
                'add (meDataWrite t k) (mePush t k)'),
            'YmByte': (
                'let x := gvAfter s c h; let key := rhRoot (gvAfter s c (succ n)); let m := gaRam '
                '(ykExit s c n t); let p := aiBase z; let b := rhSlot key m p; let y := paWord key '
                'm p; And (YkRead d i s bill a v c step run n t key p b y) (And (RhSeat key p b y '
                'x) (YbRoute (yjRead run h) dir z y x))'),
            'YmAll': (
                'forall (j : Nat), Lt j k -> Holds (adRegion (add dst j)) -> YmByte d i s bill a v '
                'c step run h dir n t (add dst j)'),
            'YmSide': (
                'And (YcSide (seLink gePC i) s a v c h dir dst k (yjRead run h)) (KnHit dst k -> '
                'YmLatest d i s bill a v c step run h dir dst k)'),
        }
        for module, proof, owner, sites in (
            ('Target', 'ymTarget', 'ygReturn', (
                ('boot (succ n)', 'boot n'), ('s c t', 's c n'),
                ('(aiBase z)', '(aiBase t)'))),
            ('Mark', 'ymStamp', 'YmStamp', (
                ('add t (succ n)', 'add t n'), ('ykExit s c n t', 'ykExit s c n r'),
                ('dst k n t r)', 'dst k n t t)'))),
            ('Proof', 'ymLatest', 'YmLatest', (
                ('KsLast search h n', 'KsLast search h t'),
                ('dir dst k n t r', 'dir dst k n t t'))),
            ('Proof', 'ymPositive', 'YmPositive', (
                ('gvAfter s c h', 'gvAfter s c (succ h)'),
                ('step run h', 'step run (succ h)'))),
            ('Bus', 'ymPair', 'meRead', (
                ('(mePop t k)', 'zero'), ('meDataRead t k', 'mePop t k'))),
            ('Bus', 'ymPair', 'meWrite', (
                ('(mePush t k)', 'zero'), ('meDataWrite t k', 'mePush t k'))),
            ('Byte', 'ymByte', 'YmByte', (
                ('aiBase z', 'aiBase n'), ('rhSlot key m p', 'rhSlot key m z'),
                ('paWord key m p', 'paWord key m z'), ('yjRead run h', 'yjRead run n'))),
            ('Span', 'ymAll', 'YmAll', (
                ('Lt j k', 'Lt j dst'), ('n t (add dst j)', 'n t dst'))),
            ('Side', 'ymSide', 'YmSide', (
                ('KnHit dst k', 'KnHit k dst'), ('yjRead run h', 'yjRead run (succ h)'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Yam' + module, proof, owner, *sites[0],
                          factory=(symbolic[owner], expected[owner]), more=sites[1:])

    def test_physical_unmasked_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, sites in (
            ('Proof', 'ynLaw', (
                ('mdRun d p', 'mdRun d v'), ('mdOne d p', 'mdOne d irq'))),
            ('Proof', 'ynCut', (
                ('ynFirst roll s', 'ynFirst s roll'),)),
            ('Proof', 'ynTurn', (
                ('ynAbort s c h', 'ynAbort t c h'), ('ynAbort s c h', 'ynAbort s c zero'))),
            ('Open', 'ynPrefix', (
                ('pass h', 'pass k'), ('congr SpConfig SpTick t', 'congr SpConfig SpTick s'))),
            ('History', 'ynHistory', (
                ('prAppendEq s', 'prAppendEq t'), ('prAppend h x', 'prAppend r x'))),
            ('Pass', 'ynPass', (
                ('ycOld l s a v c h (a x)', 'ycOld l s a v c h a'), ('gvTest (mdGate v kvRoot)', 'gvTest v'))),
            ('Gap', 'ynGap', (
                ('give t src dst k eq', 'give t dst src k eq'), ('give t src dst k eq', 'give t src dst src eq'))),
            ('Span', 'ynMiss', (
                ('gmWidth zero k pos', 'gmWidth k k pos'),
                ('gmWidth zero k pos', 'gmWidth zero base pos'))),
            ('Abort', 'ynAbort', (
                ('prAppendEq s c h', 'prAppendEq s c zero'),
                ('let r := spRun s h', 'let r := spRun s zero'))),
            ('First', 'ynFirst', (
                ('PlExact b n k', 'PlExact b k n'), ('Le k n', 'Le n k'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Yawn' + module, proof, 'theorem ' + proof, *sites[0], more=sites[1:])

    def test_physical_mask_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Concrete mismatches unfold the machine past the checker budget.
        # Check the original closure first, then vary only the symbolic wiring.
        wires = {
            'yoMask': ('(andB : Bit -> Bit -> Bit) (yoProbe : SpMap -> Nat -> GvAsk -> Bit) '
                       '(yjRead : YjTrace -> Nat -> SpMap) (yjHistory : YjTrace -> Nat -> SpHistory) '
                       '(shFinal : SpHistory -> SpConfig)',
                       'andB (b h) (yoProbe (yjRead run h) p (a (shFinal (yjHistory run h))))'),
            'yoLane': ('(beq : Nat -> Nat -> Bit) (pbLoc : SpMap -> SpMap) (add : Nat -> Nat -> Nat)',
                       'fun (j : Nat) => beq (pbLoc u (add dst j)) p'),
            'meWrite': ('(add : Nat -> Nat -> Nat) (meDataWrite mePush : MeTag -> Nat -> Nat)',
                        'add (meDataWrite t k) (mePush t k)'),
            'maFlat': ('(pick : forall (A: Type), Bit -> A -> A -> A) (leb : Nat -> Nat -> Bit) '
                       '(natSub : Nat -> Nat -> Nat) (gjHigh : Nat)',
                       'pick Nat (leb gjHigh a) (natSub a gjHigh) a'),
            'gvAfter': ('(shFinal : SpHistory -> SpConfig) (spRun : SpStep -> Nat -> SpConfig -> SpHistory)',
                        'shFinal (spRun s i c)'),
            'ygReturn': ('(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (gaRam : SpConfig -> SpMap) '
                         '(ybLoc : Nat -> Nat -> Nat) (paWord : Nat -> SpMap -> Nat -> Nat) '
                         '(rhRoot : SpConfig -> Nat) (aiBase : Nat -> Nat)',
                         'let c := gvAfter s boot (succ n); let m := gaRam (gvAfter s c t); '
                         'ybLoc (paWord (rhRoot c) m (aiBase z)) z'),
        }
        for module, proof, owner, sites in (
            ('Proof', 'yoLaw', 'yoMask', (
                ('b h', 'b p'), ('yjRead run h', 'yjRead run p'),
                ('yjHistory run h', 'yjHistory run p'), ('run h) p', 'run h) h'))),
            ('Last', 'yoFinal', 'yoLane', (
                ('add dst j', 'add dst dst'), ('add dst j', 'add p j'))),
            ('Touch', 'yoHit', 'yoLane', (
                ('add dst j', 'dst'), (')) p', ')) j'))),
            ('Ticket', 'yoTicket', 'ygReturn', (
                ('succ n', 'n'), ('s c t', 's boot t'))),
            ('Flat', 'yoFlat', 'maFlat', (
                ('leb gjHigh a', 'leb a gjHigh'), ('natSub a gjHigh', 'natSub gjHigh a'))),
            ('Proof', 'yoWin', 'yoLane', (
                ('add dst j', 'add dst p'), (')) p', ')) dst'))),
            ('Allow', 'yoLaneLaw', 'gvAfter', (('s i c', 's zero c'),)),
            ('Clock', 'yoClock', 'gvAfter', (('s i c', 's (succ i) c'),)),
            ('Back', 'yoBack', 'meWrite', (
                ('mePush t k', 'zero'), ('meDataWrite t k', 'zero'))),
            ('Action', 'yoLast', 'meWrite', (
                ('mePush t k', 'meDataWrite t k'), ('meDataWrite t k', 'mePush t k'))),
            ('Proof', 'yoRoute', 'maFlat', (
                ('natSub a gjHigh', 'a'), ('gjHigh) a', 'gjHigh) gjHigh'))),
        ):
            with self.subTest(proof=proof):
                self.pair('York' + module, proof, owner, *sites[0], factory=wires[owner], more=sites[1:])

    def test_physical_scatter_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Keep each contract fixed and misroute or omit one operand in its witness.
        for proof, sites in (
            ('ypCases', (
                ('good h p ok', 'good h h ok'),
                ('facts h p diff miss', 'facts p p diff miss'))),
            ('ypIntervals', (
                ('le_trans (succ h) r k', 'le_trans (succ h) k k'),
                ('ypSame s t c k h p', 'ypSame s t c n h p'))),
            ('ypGood', (
                ('access h p diff', 'access h h diff'),
                ('access h p diff', 'access p p diff'))),
            ('ypWrite', (
                ('finish t src dst k x j', 'finish t dst src k x j'),
                ('finish t src dst k', 'finish t src dst j'))),
            ('ypLane', (
                ('j p ok lt loc', 'k p ok lt loc'),)),
            ('ypCells', (
                ('yhBlock f cause predict', 'yhBlock f predict'),)),
            ('ypHeld', (
                ('n k h p cut', 'n k p p cut'),
                ('good h p', 'good h h'))),
            ('ypSame', (
                ('gaRam (shFinal r) p', 'gaRam (shFinal r) h'),
                ('atByte (succ h) lt', 'atByte h lt'))),
            ('ypMark', (
                ('take t src dst k j', 'take t dst src k j'),
                ('take t src dst k j', 'take t dst dst k j'),
                ('dst k j tag lane', 'dst j j tag lane'))),
            ('ypGap', (
                ('h p issue diff', 'h h issue diff'),)),
        ):
            with self.subTest(proof=proof):
                self.pair('YardstickProof', proof, 'theorem ' + proof,
                          *sites[0], more=sites[1:])

    def test_physical_region_controls(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('YardageFold', 'ysFold', 'ksAny', 'Bit) no', 'Bit) yes', more=(
            ('f j', 'f (succ j)'), ('orB (f j) past', 'orB (f j) no')))
        # Abstract the expensive callees, retaining their actual specialization
        # and the complete consuming proof in each positive closure.
        aim = ('(pbLoc : SpMap -> SpMap) (add : Nat -> Nat -> Nat)',
               'fun (j : Nat) => area (pbLoc u (add dst j))')
        quiet = ('(ysNow : LoView -> GvProbe -> SpConfig -> Bit) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig)',
                 'notB (ysNow area a (gvAfter s c h))')
        for module, proof, owner, factory, sites in (
            ('Flag', 'ysPositive', 'ysAim', aim, (
                ('add dst j', 'add dst (succ j)'), ('add dst j', 'dst'),
                ('pbLoc u (add dst j)', 'add dst j'))),
            ('Need', 'ysNeed', 'meWrite', (
                '(meDataWrite mePush : MeTag -> Nat -> Nat) (add : Nat -> Nat -> Nat)',
                'add (meDataWrite t k) (mePush t k)'), (
                ('meDataWrite t k', 'mePush t k'), ('mePush t k', 'zero'),
                ('meDataWrite t k', 'meDataWrite t (succ k)'))),
            ('Proof', 'ysBoth', 'YsBoth', (
                '(ysProbe : LoView -> SpMap -> GvAsk -> Bit) (YsAny : LoView -> SpMap -> GvAsk -> Prop)',
                'Iff (Holds (ysProbe area u q)) (YsAny area u q)'), (
                ('ysProbe area u q', 'ysProbe area u gvSkip'),
                ('YsAny area u q', 'YsAny area u gvSkip'))),
            ('Link', 'ysProbeEq', 'ysAim', aim, (
                ('add dst j', 'add j j'), ('pbLoc u', 'pbLoc (pbLoc u)'))),
            ('Proof', 'ysEqual', 'ysWatch', (
                '(ysProbe : LoView -> SpMap -> GvAsk -> Bit) (yjRead : YjTrace -> Nat -> SpMap) '
                '(yjHistory : YjTrace -> Nat -> SpHistory)',
                'ysProbe area (yjRead run h) (a (shFinal (yjHistory run h)))'), (
                ('yjRead run h', 'yjRead run (succ h)'), ('yjHistory run h', 'yjHistory run zero'))),
            ('Proof', 'ysEqual', 'ysNow', (
                '(ysProbe : LoView -> SpMap -> GvAsk -> Bit) (paWord : Nat -> SpMap -> SpMap) (rhRoot : SpConfig -> Nat)',
                'ysProbe area (paWord (rhRoot x) (gaRam x)) (a x)'), (
                ('rhRoot x', 'zero'), ('(a x)', 'gvSkip'))),
            ('Clear', 'ysOff', 'ysQuiet', quiet, (
                ('notB (ysNow area a (gvAfter s c h))', 'ysNow area a (gvAfter s c h)'),
                ('gvAfter s c h', 'c'))),
            ('Mark', 'ysMark', 'ysQuiet', quiet, (
                ('gvAfter s c h', 'gvAfter s c (succ h)'), ('gvAfter s c h', 'gvAfter s c zero'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Yardage' + module, proof, owner, *sites[0], factory=factory, more=sites[1:])

    def test_physical_fence_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Misroute one clock, address or history in the witness, not its contract.
        for module, proof, sites in (
            ('Limit', 'yuLimit', (
                ('PlFirst b k j', 'PlFirst b j k'),
                ('plFirst b i', 'plFirst b k'))),
            ('After', 'yuEnd', (
                ('stay h lt', 'stay k lt'),
                ('shFinal r) abort p', 'shFinal r) abort k'))),
            ('Suffix', 'yuSuffix', (
                ('before j e', 'before k e'),
                ('end h (stop', 'end k (stop'),
                ('rest h early', 'rest k early'))),
            ('Free', 'yuFirst', (
                ('rest h hk', 'rest j hk'),
                ('off q p', 'off p q'))),
            ('Point', 'yuPoint', (
                ('guard) h hk', 'guard) k hk'),
                ('pref h hk', 'pref p hk'),
                ('guard) h hk', 'guard) p hk'))),
            ('Proof', 'yuFrame', (
                ('off p inside', 'off h inside'),
                ('n k h p facts', 'n k p h facts'),
                ('yuEnd s c roll p k', 'yuEnd s c roll k p'))),
            ('Proof', 'yuTrace', (
                ('allow j lt', 'allow k lt'),)),
            ('Proof', 'yuLaw', (
                ('plFirst quiet k;', 'plFirst k quiet;'),
                ('ysQuiet area s a c;', 'ysQuiet area a s c;'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Yule' + module, proof, 'theorem ' + proof,
                          *sites[0], more=sites[1:])

    def test_physical_composition(self):
        (self.work / 'ElfPayload.form').touch()
        # Concrete mismatches unfold the machine to exhaustion. Check each
        # complete proof before and after factoring its physical operands.
        for module, proof, owner, params, expected, sites in (
            ('YaleTwo', 'yvPair', 'YvPair',
             '(qiRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> YjTrace) '
             '(qwRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> YjTrace) '
             '(kvRoot : GxPublic Nat) (YvTrack : DdFetch -> SeImage -> SpStep -> SpStep -> '
             'GvProbe -> LoView -> SpConfig -> PrEngine -> YjTrace -> SpStep -> YdSteps -> Prop)',
             'let goal := fun (run : YjTrace) => YvTrack d i s bill a v c step run t roll; And '
             '(goal (qiRun step a kvRoot c drop)) (goal (qwRun step a kvRoot c drop))', (
                 ('qiRun step', 'qwRun step'),
                 ('qwRun step', 'qiRun step'),
                 ('qiRun step a kvRoot', 'qiRun step a (fun (pc : Nat) (ls : NList) (r w : SpMap) => r four)'),
                 ('qwRun step a kvRoot', 'qwRun step a (fun (pc : Nat) (ls : NList) (r w : SpMap) => r four)'),
             )),
            ('YalePost', 'yvTrack', 'YvTrack',
             '(And : Prop -> Prop -> Prop) (YjFacts : DdFetch -> SeImage -> SpStep -> SpStep -> '
             'GvProbe -> LoView -> SpConfig -> PrEngine -> YjTrace -> Prop) (YmPositive : '
             'DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> SpConfig -> '
             'PrEngine -> YjTrace -> Prop) (YoLaw : DdFetch -> SeImage -> SpStep -> SpStep -> '
             'GvProbe -> LoView -> SpConfig -> PrEngine -> YjTrace -> Prop) (YpCases : DdFetch '
             '-> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> SpConfig -> PrEngine -> '
             'YjTrace -> Prop) (YvBounds : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> '
             'LoView -> SpConfig -> PrEngine -> YjTrace -> SpStep -> YdSteps -> Prop)',
             'And (YjFacts d i s bill a v c step run) (And (YmPositive d i s bill a v c step '
             'run) (And (YoLaw d i s bill a v c step run) (And (YpCases d i s bill a v c step '
             'run) (YvBounds d i s bill a v c step run t roll))))', (
                 ('YjFacts d i s bill', 'YjFacts d i s s'),
                 ('YmPositive d i s bill', 'YmPositive d i s s'),
                 ('YoLaw d i s bill', 'YoLaw d i s s'),
                 ('YpCases d i s bill', 'YpCases d i s s'),
             )),
            ('YaleCurve', 'yvBounds', 'YvBounds',
             '(And : Prop -> Prop -> Prop) (YpIntervals : DdFetch -> SeImage -> SpStep -> SpStep '
             '-> GvProbe -> LoView -> SpConfig -> PrEngine -> YjTrace -> SpStep -> YdSteps -> '
             'Nat -> Nat -> Prop) (YuAll : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> '
             'LoView -> SpConfig -> PrEngine -> YjTrace -> SpStep -> YdSteps -> Nat -> Nat -> '
             'Prop) (plFirst : (Nat -> Bit) -> Nat -> Nat) (ycTest : SiImage -> SpStep -> '
             'GvProbe -> LoView -> SpConfig -> Nat -> Bit) (seLink : Nat -> SeImage -> SiImage) '
             '(gePC : Nat)',
             'let b := ycTest (seLink gePC i) s a v c; forall (n : Nat), let k := plFirst b n; '
             'And (YpIntervals d i s bill a v c step run t roll n k) (YuAll d i s bill a v c '
             'step run t roll n k)', (
                 ('n k) (YuAll', 'k n) (YuAll'),
                 ('run t roll n k) (YuAll', 'run s roll n k) (YuAll'),
                 ('YuAll d i s bill', 'YuAll d i t bill'),
             )),
            ('YaleBook', 'yvInput', 'YjInput',
             '(And : Prop -> Prop -> Prop) (QyBook : DdFetch -> SeImage -> SpStep -> SpStep -> '
             'GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Nat -> PrEngine -> PeLog -> Prop) '
             '(kvRoot : GxPublic Nat) (QhRun : PrEngine -> SpStep -> GvProbe -> GxPublic Nat -> '
             'SpConfig -> PeLog -> Prop)',
             'And (QhRun step s a kvRoot c drop) (forall (h : Nat), QyBook d i s bill a v kvRoot '
             'c h step drop)', (
                 ('QyBook d i s bill', 'QyBook d i s s'),
                 ('v kvRoot', 'v (fun (pc : Nat) (ls : NList) (r w : SpMap) => r four)'),
             )),
            ('YaleProof', 'yvHistory', 'YvHistory',
             '(And : Prop -> Prop -> Prop) (YvPair : DdFetch -> SeImage -> SpStep -> SpStep -> '
             'GvProbe -> LoView -> SpConfig -> PrEngine -> SpStep -> YdSteps -> PeLog -> Prop) '
             '(mdRun : DdFetch -> SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> '
             'GxInterrupt -> SpStep) (mdLedger : SiImage -> LrActions -> SxPermit -> GxPublic '
             'Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep) (kvRoot : GxPublic '
             'Nat) (YnAudit : SiImage -> SpStep -> SpStep -> GvProbe -> LoView -> SpConfig -> '
             'YdSteps -> Prop) (mdGate : LoView -> GxPublic Nat -> SxPermit) (gvAll : SxPermit) '
             '(mdAsk : DdFetch -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt '
             '-> GvProbe) (qrCPU : DdFetch -> SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig '
             '-> Bit) -> GxInterrupt -> PrEngine) (ydGuard : SiImage -> DdFetch -> LoView -> '
             'GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpConfig -> YdSteps) (seLink : Nat '
             '-> SeImage -> SiImage) (gePC : Nat)',
             'let l := seLink gePC i; let irq := gxPublic Bit en; let g := mdGate v kvRoot; let '
             's := mdRun d g kvRoot dev irq send; let t := mdRun d gvAll kvRoot dev irq send; '
             'let bill := mdLedger l plan g kvRoot dev irq send; let a := mdAsk d kvRoot dev irq '
             'send; let step := qrCPU d g kvRoot dev irq send; let roll := ydGuard l d v dev irq '
             'send c; And (YnAudit l s t a v c roll) (forall (drop : PeLog), YvPair d i s bill a '
             'v c step t roll drop)', (
                 ('YvPair d i s bill', 'YvPair d i t bill'),
                 ('step t roll', 'step s roll'),
                 ('plan g kvRoot', 'plan gvAll kvRoot'),
             )),
            ('YaleProof', 'yvWeave', 'YvInstall',
             '(And : Prop -> Prop -> Prop) (GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
             '(seLink : Nat -> SeImage -> SiImage) (gePC : Nat) (YkSites : SeImage -> Prop) '
             '(YvFrom : DdFetch -> SeImage -> LrActions -> SpConfig -> Prop)',
             'And (YkSites i) (forall (c : SpConfig), GdLoaded gePC (seLink gePC i) c -> YvFrom '
             'd i plan c)', (
                 ('GdLoaded gePC', 'GdLoaded (succ gePC)'),
                 ('seLink gePC', 'seLink zero'),
             )),
            ('YamCert', 'ymLaw', 'YmCheck',
             '(YmPositive : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> '
             'SpConfig -> PrEngine -> YjTrace -> Prop)',
             'forall (d : DdFetch) (s bill : SpStep) (a : GvProbe) (v : LoView) (c : SpConfig) '
             '(step : PrEngine) (run : YjTrace), YjFacts d i s bill a v c step run -> YmPositive '
             'd i s bill a v c step run', (
                 ('YmPositive d i s bill', 'YmPositive d i s s'),
                 ('YmPositive d i s bill', 'YmPositive d i bill bill'),
             )),
            ('YardstickCert', 'ypLaw', 'YpBound',
             '(YpIntervals : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> '
             'SpConfig -> PrEngine -> YjTrace -> SpStep -> YdSteps -> Nat -> Nat -> Prop)',
             'forall (t : SpStep) (roll : YdSteps) (n k : Nat), YnCut (seLink gePC i) s t a v c '
             'roll n k -> YpIntervals d i s bill a v c step run t roll n k', (
                 ('run t roll n k', 'run t roll k n'),
                 ('run t roll', 'run s roll'),
             )),
        ):
            with self.subTest(proof=proof):
                self.pair(module, proof, owner, *sites[0], factory=(params, expected), more=sites[1:])

    def test_switch_closure(self):
        (self.work / 'ElfPayload.form').touch()
        # Compare expensive switch dependencies symbolically, then recheck
        # the full proof with their concrete definitions. ZoneLast is direct.
        init = "(NsInit : NbViews -> Nat -> SpMap -> SpMap -> NbFiles -> SpConfig -> Prop)"
        wires = {
            "nbOpen": ("(nbBlend : LoView -> SpMap -> SpMap -> SpMap)",
                       "mdPut (nbBlend v (gaRam c) m) c"),
            "NsInit": ("(NbWhole : SpMap -> SpMap -> NbFiles -> Prop) "
                       "(NbSaved : SpMap -> SpConfig -> Prop) (LoCfg : LoView -> SpConfig -> SpConfig -> Prop)",
                       "And (NbWhole a m b) (And (NbSaved a e) (LoCfg (v j) (b j) e))"),
            "nsSave": ("(nbFile : NbFiles -> Nat -> SpConfig -> NbFiles) "
                       "(nbClose : LoView -> SpConfig -> SpConfig -> SpConfig)",
                       "nbFile b i (nbClose (v i) (b i) d)"),
            "ZaNext": (init + " (nsSave : NbViews -> NbFiles -> Nat -> SpConfig -> NbFiles)",
                       "NsInit v j a (gaRam y) (nsSave v b j y) e"),
            "ZaOther": (init + " (nsSave : NbViews -> NbFiles -> Nat -> SpConfig -> NbFiles) "
                        "(zaLast : NbViews -> ZaTurn -> Nat -> Nat -> SpMap -> NbFiles -> SpConfig)",
                        "forall (j i n : Nat) (m : SpMap) (b : NbFiles) (e : SpConfig), "
                        "NsInit v j a m b e -> Same (beq i j) no -> let y := zaLast v run i n m b; "
                        "NsInit v j a (gaRam y) (nsSave v b i y) e"),
            "ZaActive": (init + " (LoVisible : LoView -> SpHistory -> SpHistory -> Prop) "
                         "(ZaNext : NbViews -> Nat -> SpMap -> NbFiles -> SpConfig -> SpConfig -> Prop) "
                         "(nbOpen : LoView -> SpMap -> SpConfig -> SpConfig)",
                         "forall (j n : Nat) (m : SpMap) (b : NbFiles) (e : SpConfig), NsInit v j a m b e -> "
                         "let x := nbOpen (v j) m (b j); let h := run j n x; let g := run j n e; "
                         "And (LoVisible (v j) h g) (And (Eq Nat (pay j n x) (pay j n e)) "
                         "(ZaNext v j a b (shFinal h) (shFinal g)))"),
        }
        for module, proof, owner, sites in (
            ('ZoneRestore', 'zaRestored', 'nbOpen', (
                ('(gaRam c) m', 'm (gaRam c)'), ('(gaRam c) m', 'm m'))),
            ('ZoneRestore', 'zaFinal', 'NsInit', (
                ('NbSaved a e', 'NbSaved m e'), ('(b j) e', 'e (b j)'))),
            ('ZoneSave', 'zaSaved', 'nsSave', (
                ('nbFile b i', 'nbFile b (succ i)'), ('(b i)', '(b (succ i))'),
                ('(v i)', '(v (succ i))'))),
            ('ZoneLast', 'zaEnd', 'zePeak', (
                ('spPeak live g', 'spPeak live h'), ('LoCfg v c d', 'LoCfg v d c'))),
            ('ZoneLast', 'zaTotal', 'zeAll', (
                ('spTotal f h', 'spTotal f g'), ('spTotal f g', 'spTotal f h'))),
            ('ZoneClose', 'zaNext', 'ZaNext', (
                ('gaRam y', 'gaRam e'), ('v b j y', 'v b j e'))),
            ('ZoneOther', 'zaOther', 'ZaOther', (
                ('beq i j', 'beq j i'), ('v b i y', 'v b j y'),
                ('run i n', 'run j n'))),
            ('ZoneProof', 'zaActive', 'ZaActive', (
                ('run j n e', 'run n j e'), ('pay j n x', 'pay j n e'),
                ('(shFinal g)', '(shFinal h)'), ('(b j)', '(b n)'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], factory=wires.get(owner), more=sites[1:])

    def test_switch_erasure(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct mismatches exhaust conversion on the saved state. Factor only
        # the disputed operand and feed it back into the real proof closure.
        class SwitchControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                context, kind, args, wrong = params
                operand = expected if context.replace('@', expected) in line else wrong
                site = context.replace('@', operand)
                self.assertEqual(line.count(site), 1)
                helper = f'def zbtArg ({args} : {kind}) : {kind} := {operand}\n\n'
                wired = line.replace(site, context.replace('@', f'(zbtArg {args})'))
                return super().quay_factory('zbtArg', helper, '', expected) + wired

        control = SwitchControl()
        control.work, control.cut = self.work, self.cut
        control.subTest = self.subTest
        for module, proof, owner, sites in (
            ('Empty', 'zbEmpty', 'zbRead', (
                ('(v @)', 'Nat', 'j', 'j', '(succ j)'),
                ('(b @)', 'Nat', 'j', 'j', '(succ j)'))),
            ('Own', 'zbOwn', 'zbGo', (
                ('owner @;', 'Nat', 'z', 'z', '(succ z)'),
                ('width @;', 'Nat', 'z i', 'z', 'i'),
                ('run @ n x', 'Nat', 'i n', 'i', 'n'),
                ('run i @ x', 'Nat', 'n z', 'n', 'z'),
                ('pay i @ x', 'Nat', 'n i', 'n', 'i'),
                ('event @ n h', 'Nat', 'i z', 'i', 'z'),
                ('nsSave v b @ y', 'Nat', 'i n', 'i', 'n'))),
            ('Other', 'zbSkip', 'zbPlan', (
                ('beq (owner z) @', 'Nat', 'j z', 'j', 'z'),
                ('width @)', 'Nat', 'z j', 'z', 'j'),
                ('tail) @)', 'NList', 'tail q', 'tail', 'q'))),
            ('Other', 'zbSkip', 'zbPick', (
                ('beq i @', 'Nat', 'j i', 'j', 'i'),
                ('f @ h u', 'Nat', 'n u', 'n', 'u'),
                ('f n h @ x', 'Nat', 'u n', 'u', 'n'))),
            ('Own', 'zbOwn', 'zbSolo', (
                ('run @ n c', 'Nat', 'j n', 'j', 'n'),
                ('run j @ c', 'Nat', 'n j', 'n', 'j'),
                ('pay j @ c', 'Nat', 'n j', 'n', 'j'),
                ('f @ h', 'Nat', 'n j', 'n', 'j'))),
            ('Pair', 'zbPair', 'ZbAt', (
                ('zbPlan @ width', 'SpMap', 'owner width', 'owner', 'width'),
                ('zbView v run pay owner @', 'SpMap', 'width owner', 'width', 'owner'))),
            ('Proof', 'zbErase', 'ZbErase', (
                ('pay @ width', 'SpMap', 'owner width', 'owner', 'width'),)),
        ):
            for context, kind, args, old, new in sites:
                with self.subTest(owner=owner, context=context):
                    control.pair('Zephyr' + module, proof, owner, context.replace('@', old),
                                 context.replace('@', new), factory=((context, kind, args, new), old))

    def test_switch_ledger_controls(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('ZestCost', 'zcEnd', 'zcNone', ':= zero', ':= succ zero')

        # Direct mismatches unfold the machine until fuel runs out. Factor only
        # the selected operand, then recheck the real proof at its actual inputs.
        class LedgerControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                context, binders, args, kind, wrong = params
                operand = expected if context.replace('@', expected) in line else wrong
                site = context.replace('@', operand)
                self.assertEqual(line.count(site), 1)
                helper = f'def zctArg {binders} : {kind} := {operand}\n\n'
                wired = line.replace(site, context.replace('@', f'(zctArg {args})'))
                return super().quay_factory('zctArg', helper, '', expected) + wired

        control = LedgerControl()
        control.work, control.cut = self.work, self.cut
        maps = '(owner width : SpMap)'
        cost = '(u x n : Nat)'
        for module, proof, owner, context, binders, kind, old, new in (
            ('Pool', 'zcPool', 'zcRam', 'pay @ width', maps, 'SpMap', 'owner', 'width'),
            ('Pool', 'zcPool', 'zcFiles', 'pay owner @', maps, 'SpMap', 'width', 'owner'),
            ('Empty', 'zcEmpty', 'zbGo', 'NsLast A) @', '(A : Type) (end : NsLast A) (owner : SpMap)',
             '(NsLast A)', 'end', '(fun (m : SpMap) (b : NbFiles) => end owner b)'),
            ('Queue', 'zcPush', 'zbGo', 'let i := @ z', maps, 'SpMap', 'owner', 'width'),
            ('Queue', 'zcPush', 'zbGo', 'let n := @ z', maps, 'SpMap', 'width', 'owner'),
            ('Queue', 'zcPush', 'zbGo', 'm (b @)', '(i z : Nat)', 'Nat', 'i', 'z'),
            ('Queue', 'zcPush', 'zbGo', 'run i @ x', '(n z : Nat)', 'Nat', 'n', 'z'),
            ('Queue', 'zcPush', 'zbGo', 'event @ n h', '(i z : Nat)', 'Nat', 'i', 'z'),
            ('Queue', 'zcPush', 'zbGo', 'pay i @ x', '(n i : Nat)', 'Nat', 'n', 'i'),
            ('Queue', 'zcPush', 'zbGo', 'tail (@)', '(y : SpConfig) (m : SpMap)', 'SpMap', 'gaRam y', 'm'),
            ('Queue', 'zcPush', 'zbGo', 'nsSave v b @ y', '(i z : Nat)', 'Nat', 'i', 'z'),
            ('Queue', 'zcPush', 'zbGo', 'nsSave v b i @', '(y x : SpConfig)', 'SpConfig', 'y', 'x'),
            ('Cost', 'zcPublic', 'zcCharge', 'add (@)', '(nrPad : LoView -> Nat) (v : LoView)', 'Nat', 'nrPad v', 'zero'),
            ('Cost', 'zcPublic', 'zcCharge', 'add @ (spTotal', cost, 'Nat', 'u', 'n'),
            ('Cost', 'zcPublic', 'zcCharge', 'add u (@)', '(f : NrRate) (h : SpHistory)', 'Nat', 'spTotal f h', 'zero'),
            ('Cost', 'zcPublic', 'zcCharge', 'h))) @', cost, 'Nat', 'x', 'u'),
            ('Proof', 'zcEq', 'ZcEq', 'rate @ width A', maps, 'SpMap', 'owner', 'width'),
            ('Proof', 'zcPaid', 'zcBill', 'pay owner @ j', maps, 'SpMap', 'width', 'owner'),
            ('Proof', 'zcPaid', 'zcBill', 'width @ Nat', '(j : Nat)', 'Nat', 'j', 'zero'),
            ('Proof', 'zcPaid', 'zcBill', 'zcCharge (v @)', '(j : Nat)', 'Nat', 'j', 'zero'),
            ('Proof', 'zcLaw', 'ZcRun', 'ZcPaid v a run @', '(pay rate : ZaPay)', 'ZaPay', 'pay', 'rate'),
        ):
            with self.subTest(proof=proof, owner=owner, context=context):
                args = ' '.join(re.findall(r'\(([\w ]+) :', binders))
                control.pair('Zest' + module, proof, owner, context.replace('@', old), context.replace('@', new),
                             factory=((context, binders, args, kind, new), old))

    def test_switch_actual_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Direct mismatches exhaust normalization. Check the real specialization
        # and reject each wrong operand separately at the symbolic wire.
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, params, expected, sites in (
            ('Price', 'zdExact', 'zdCount',
             '(pnBill : PeLog -> PeLog -> Nat -> Nat) (ptAsk : SpStep -> GvProbe -> SpConfig -> '
             'PeLog) (qwKeep : SpStep -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> PeLog)',
             'pnBill (ptAsk t a c) (qwKeep t a root c drop) n', (
                ('drop) n', 'drop) zero'), ('drop) n', 'drop) (succ n)'))),
            ('Price', 'zdExact', 'zdPay',
             '(qwRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> (forall (A: Type), '
             'Nat -> PrObserve A -> A))',
             'qwRun step a root c drop Nat n prPrice', (
                ('Nat n prPrice', 'Nat zero prPrice'), ('Nat n prPrice', 'Nat (succ n) prPrice'))),
            ('Low', 'zdPair', 'ZdPair',
             '(zdRun : PrEngine -> GvProbe -> GxPublic Nat -> PeLog -> Nat -> SpConfig -> SpHistory) '
             '(zdPay : PrEngine -> GvProbe -> GxPublic Nat -> PeLog -> Nat -> SpConfig -> Nat) '
             '(LoVisible : LoView -> SpHistory -> SpHistory -> Prop)',
             'And (LoVisible v (zdRun step a root drop n c) (zdRun step a root drop n e)) (Eq Nat '
             '(zdPay step a root drop n c) (zdPay step a root drop n e))', (
                ("n c) (zdRun", "n e) (zdRun"), ("zdRun step a root drop n e", "zdRun step a root drop n c"),
                ("n c) (zdPay", "n e) (zdPay"), ("zdPay step a root drop n e", "zdPay step a root drop n c"))),
            ('Right', 'zdRight', 'QyBook',
             '(QyAt : DdFetch -> SeImage -> SpStep -> SpStep -> GvProbe -> LoView -> GxPublic Nat -> '
             'SpConfig -> Nat -> SpHistory -> SpTick -> SpMap -> Prop) (qiRun : PrEngine -> GvProbe '
             '-> GxPublic Nat -> SpConfig -> PeLog -> (forall (A: Type), Nat -> PrObserve A -> A)) '
             '(qwRun : PrEngine -> GvProbe -> GxPublic Nat -> SpConfig -> PeLog -> (forall (A: Type), '
             'Nat -> PrObserve A -> A)) (prIssue : PrEngine -> GxPublic Nat -> PrObserve SpTick) '
             '(qiRead : GxPublic Nat -> PrObserve SpMap)',
             'let H := QyAt d i t bill a v root c n; let L := qiRun step a root c drop; let R := '
             'qwRun step a root c drop; And (H (L SpHistory n prHistoryOf) (L SpTick n (prIssue step '
             'root)) (L SpMap n (qiRead root))) (H (R SpHistory n prHistoryOf) (R SpTick n (prIssue '
             'step root)) (R SpMap n (qiRead root)))', (
                ('t bill a v root c n;', 't t a v root c n;'),
                ('t bill a v root c n;', 'bill bill a v root c n;'))),
            ('Stable', 'zdStable', 'QyAt',
             '(spRun : SpStep -> Nat -> SpConfig -> SpHistory) (MkStable : LoView -> SpConfig -> '
             'SpConfig -> Prop) (gaRam : SpConfig -> SpMap) (QyFresh : Nat -> SpMap -> SpMap -> Prop) '
             '(shFinal : SpHistory -> SpConfig) (ocRoot : GxPublic Nat -> SpConfig -> Nat) (MkChecked '
             ': DdFetch -> SeImage -> SpStep -> SpStep -> GxPublic Nat -> SpConfig -> Prop) (MnIssue '
             ': SpStep -> GvProbe -> LoView -> GxPublic Nat -> SpConfig -> Prop) (QyPay : LoView -> '
             'Nat -> SpMap -> SpMap -> Prop)',
             'let x := shFinal h; let r := ocRoot root x; let m := gaRam x; And (Eq SpHistory h '
             '(spRun bill n c)) (And (MkStable v c x) (And (MkChecked d i t bill root x) (And '
             '(MnIssue t a v root x) (And (Eq SpTick z (bill x)) (And (QyFresh r m u) (QyPay v r m '
             'u))))))', (
                ('spRun bill', 'spRun t'), ('MkStable v c x', 'MkStable v x c'),
                ('(bill x)', '(t x)'), ('gaRam x', 'gaRam c'))),
            ('Save', 'zdSaved', 'ZdTick',
             '(spRun : SpStep -> Nat -> SpConfig -> SpHistory) (zdCount : SpStep -> GvProbe -> '
             'GxPublic Nat -> PeLog -> Nat -> SpConfig -> Nat) (zdRun : PrEngine -> GvProbe -> '
             'GxPublic Nat -> PeLog -> Nat -> SpConfig -> SpHistory) (zdPay : PrEngine -> GvProbe -> '
             'GxPublic Nat -> PeLog -> Nat -> SpConfig -> Nat) (shFinal : SpHistory -> SpConfig) '
             '(MkStable : LoView -> SpConfig -> SpConfig -> Prop)',
             'let h := zdRun step a root drop n c; And (Eq SpHistory h (spRun bill n c)) (And '
             '(MkStable v c (shFinal h)) (Eq Nat (zdPay step a root drop n c) (zdCount t a root drop '
             'n c)))', (
                ('spRun bill', 'spRun t'), ('zdCount t', 'zdCount bill'))),
            ('Proof', 'zdOne', 'ZdTick',
             '(MkStable : LoView -> SpConfig -> SpConfig -> Prop) (zdRun : PrEngine -> GvProbe -> '
             'GxPublic Nat -> PeLog -> Nat -> SpConfig -> SpHistory) (zdPay : PrEngine -> GvProbe -> '
             'GxPublic Nat -> PeLog -> Nat -> SpConfig -> Nat) (shFinal : SpHistory -> SpConfig) '
             '(spRun : SpStep -> Nat -> SpConfig -> SpHistory) (zdCount : SpStep -> GvProbe -> '
             'GxPublic Nat -> PeLog -> Nat -> SpConfig -> Nat)',
             'let h := zdRun step a root drop n c; And (Eq SpHistory h (spRun bill n c)) (And '
             '(MkStable v c (shFinal h)) (Eq Nat (zdPay step a root drop n c) (zdCount t a root drop '
             'n c)))', (
                ('MkStable v c (shFinal h)', 'MkStable v c c'),
                ('MkStable v c (shFinal h)', 'MkStable v (shFinal h) c'))),
            ('Proof', 'zdSingle', 'ZdSingle',
             '(gePC : Nat) (gxPublic : forall (T: Type), GxPublic T -> SpConfig -> T) (GdLoaded : Nat -> SiImage -> SpConfig -> Prop) (LoCfg : LoView -> SpConfig -> SpConfig '
             '-> Prop) (seLink : Nat -> SeImage -> SiImage) (ZdTick : SpStep -> SpStep -> GvProbe -> '
             'LoView -> GxPublic Nat -> PrEngine -> SpConfig -> PeLog -> Nat -> Prop) (ZdPair : '
             'GvProbe -> LoView -> GxPublic Nat -> PrEngine -> SpConfig -> SpConfig -> PeLog -> Nat '
             '-> Prop) (mdGate : LoView -> GxPublic Nat -> SxPermit) (mdRun : DdFetch -> SxPermit -> '
             'GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep) (mdLedger : '
             'SiImage -> LrActions -> SxPermit -> GxPublic Nat -> GxDevice -> (SpConfig -> Bit) -> '
             'GxInterrupt -> SpStep) (mdAsk : DdFetch -> GxPublic Nat -> GxDevice -> (SpConfig -> '
             'Bit) -> GxInterrupt -> GvProbe) (qrCPU : DdFetch -> SxPermit -> GxPublic Nat -> '
             'GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> PrEngine)',
             'let irq := gxPublic Bit en; let p := mdGate v root; let t := mdRun d p root dev irq '
             'send; let bill := mdLedger (seLink gePC i) plan p root dev irq send; let a := mdAsk d '
             'root dev irq send; let step := qrCPU d p root dev irq send; let ok := GdLoaded gePC '
             '(seLink gePC i); And (forall (c : SpConfig) (drop : PeLog) (n : Nat), ok c -> ZdTick t '
             'bill a v root step c drop n) (forall (c e : SpConfig) (drop : PeLog) (n : Nat), LoCfg v '
             'c e -> ok c -> ok e -> ZdPair a v root step c e drop n)', (
                ('ok c -> ok e', 'ok c -> ok c'), ('ok c -> ok e', 'ok e -> ok e'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Zeal' + module, proof, owner, *sites[0], (params, expected), more=sites[1:])

    def test_switch_link_controls(self):
        (self.work / 'ElfPayload.form').touch()
        self.pair('ZenithPair', 'zePair', 'theorem zePair', 'one c e', 'one e e',
                  more=(('one c e', 'one c c'),))

        # Comparing divergent histories directly exhausts the checker. Isolate
        # the selected operand and check the original proof through that wire.
        class LinkControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                context, binders, kind, wrong = params
                args = ' '.join(re.findall(r'\(([\w ]+) :', binders))
                operand = expected if context.replace('@', expected) in line else wrong
                site = context.replace('@', operand)
                self.assertEqual(line.count(site), 1)
                helper = f'def zetArg {binders} : {kind} := {operand}\n\n'
                wired = line.replace(site, context.replace('@', f'(zetArg {args})'))
                return super().quay_factory('zetArg', helper, '', expected) + wired

        control = LinkControl()
        control.work, control.cut = self.work, self.cut
        index = ('(j : Nat)', 'Nat', 'j', 'zero')
        steps = '(s bill : NbSteps)'
        for module, proof, owner, context, spec in (
            ('Match', 'zeSame', 'zeLedger', 'bill @', ('(j n : Nat)', 'Nat', 'j', 'n')),
            ('Match', 'zeSame', 'zeLedger', 'j) @ c', ('(j n : Nat)', 'Nat', 'n', 'j')),
            *(('Match', 'zeSame', 'zePay', f'{f} @', index) for f in ('step', 'ask', 'root', 'drop')),
            *(('Match', 'zeSame', 'zeRate', f'{f} @', index) for f in ('s', 'ask', 'root', 'drop')),
            *(('Keep', 'zeKeep', 'zeRun', f'{f} @', index) for f in ('step', 'ask', 'root', 'drop')),
            ('Tick', 'zeTick', 'theorem zeTick', 'one c drop @ x', ('(k n : Nat)', 'Nat', 'k', 'n')),
            ('Tick', 'zeTick', 'theorem zeTick', 'k x) @', ('(n : Nat)', 'Nat', 'n', 'zero')),
            ('Proof', 'zeLift', 'ZeProof', 'zeLedger @', (steps, 'NbSteps', 'bill', 's')),
            ('Proof', 'zeLift', 'ZeProof', 'zeRate @', (steps, 'NbSteps', 's', 'bill')),
            *(('Proof', 'zeLaw', 'zeCPU', f'{f} @', index) for f in ('dev', 'send', 'en')),
        ):
            with self.subTest(proof=proof, owner=owner, context=context):
                binders, kind, old, new = spec
                control.pair('Zenith' + module, proof, owner, context.replace('@', old), context.replace('@', new),
                             factory=((context, binders, kind, new), old))

    def test_switch_residue(self):
        (self.work / 'ElfPayload.form').touch()
        # Comparing expanded switch states directly exhausts the checker. Isolate
        # the selected operand and check the original proof through that wire.
        class ResidueControl(CompiledControls):
            def quay_factory(self, owner, line, params, expected):
                context, binders, kind, wrong = params
                args = ' '.join(re.findall(r'\(([\w ]+) :', binders))
                operand = expected if context.replace('@', expected) in line else wrong
                site = context.replace('@', operand)
                self.assertEqual(line.count(site), 1)
                helper = f'def zitArg {binders} : {kind} := {operand}\n\n'
                wired = line.replace(site, context.replace('@', f'(zitArg {args})'))
                return super().quay_factory('zitArg', helper, '', expected) + wired

        control = ResidueControl()
        control.work, control.cut = self.work, self.cut
        control.subTest = self.subTest
        page = ('(p : Nat)', 'Nat', 'p', '(succ p)')
        slot = ('(i : Nat)', 'Nat', 'i', '(succ i)')
        other = ('(j i : Nat)', 'Nat', 'j', 'i')
        tick = ('(i n : Nat)', 'Nat', 'i', 'n')
        for module, proof, owner, context, spec in (
            *(('Off', 'ziBlock', 'nbTake', site, page)
              for site in ('v @', 'leb gjRw @', 'avTest @ gjPages')),
            ('Store', 'ziOn', 'ziFrom', 'b @', ('(j p : Nat)', 'Nat', 'j', 'p')),
            ('Store', 'ziOn', 'ziFrom', 'j) @', ('(p j : Nat)', 'Nat', 'p', 'j')),
            ('Write', 'ziFile', 'nsSave', 'nbFile b @', slot),
            ('Write', 'ziFile', 'nsSave', 'v @', slot),
            ('Write', 'ziSealed', 'ZiSealed', 'v @', other),
            ('Write', 'ziSealed', 'ZiSealed', 'ziFrom p @ b', other),
            ('Trace', 'ziTrace', 'ziWalk', 'owner @', ('(z p : Nat)', 'Nat', 'z', 'p')),
            ('Trace', 'ziTrace', 'ziWalk', 'ziPick v p (@)', ('(owner : SpMap) (z : Nat)', 'Nat', 'owner z', 'z')),
            ('Trace', 'ziTrace', 'ziSource', 'm @', page),
            ('Trace', 'ziTrace', 'ziSource', 'owner @ q', page),
            ('Step', 'ziNext', 'ziPick', 'v @', slot),
            ('Step', 'ziNext', 'ziPick', 'ziFrom p @', ('(i p : Nat)', 'Nat', 'i', 'p')),
            ('Guard', 'ziFrozen', 'ZiFrozen', 'v @', tick),
            ('Guard', 'ziFrozen', 'ZiFrozen', 'run @ n', tick),
            ('Cover', 'ziPrivate', 'ZiPrivate', 'pay @ width', ('(owner width : SpMap)', 'SpMap', 'owner', 'width')),
            ('Cover', 'ziPrivate', 'ZiPrivate', 'v @', ('(j p : Nat)', 'Nat', 'j', 'p')),
            ('Proof', 'ziStop', 'ZiStop', 'v @', tick),
            ('Proof', 'ziStop', 'ZiStop', 'm @', page),
            ('Proof', 'ziLaw', 'ZiLaw', 'step @ bill', ('(s bill : NbSteps)', 'NbSteps', 's', 'bill')),
        ):
            with self.subTest(proof=proof, owner=owner, context=context):
                binders, kind, old, new = spec
                control.pair('Zinc' + module, proof, owner, context.replace('@', old), context.replace('@', new),
                             factory=((context, binders, kind, new), old))

    def test_switch_reset_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Missing per-guest projections and transposed inputs at the actual
        # call sites. Keep each theorem's statement and dependencies intact.
        for module, proof, sites in (
            ('Erase', 'zgErase', (
                ('let run := zeRun step ask root', 'let run := zeRun step root ask'),
                ('let pay := zePay step ask root', 'let pay := zePay step ask drop'),
                ('zeLedger bill', 'zeLedger (bill zero)'),
            )),
            ('First', 'zgFirstLaw', (
                ('watch h g u', 'watch h u g'),
                ('q m b (b j)', 'q m b b'),
                ('erase owner width j', 'erase owner width width'),
            )),
            ('Initial', 'zgInit', (
                ('let b := ntStart a reg', 'let b := ntStart a (reg j)'),
                ('ntFiles a m reg w', 'ntFiles a m reg (w j)'),
                ('ncSelf (ntView j)', 'ncSelf ntView'),
            )),
            ('Book', 'zgFree', (
                ('gvAfter t c n', 'gvAfter t n c'),
                ('GvStopped end (s end)', 'GvStopped end s'),
                ('MkChecked d i', 'MkChecked i d'),
            )),
            ('Transfer', 'zgAt', (
                ('b j n m g u', '(b j) j n m g u'),
                ('b j n m s x', 'b j n m x s'),
                ('b j n m g u', 'b j m n g u'),
            )),
            ('Rate', 'zgRate', (
                ('proof j n c', 'proof j c n'),
                ('let X := Eq SpHistory (run j n c)', 'let X := Eq SpHistory (run j n)'),
                ('MkStable (ntView j)', 'MkStable ntView'),
            )),
            ('Proof', 'zgReset', (
                ('prefix k le', 'prefix j le'),
                ('prefix k le', 'prefix n le'),
                ('zgInit a m reg w', 'zgInit a m (reg j) w'),
                ('first b j k m', 'first b j m k'),
            )),
        ):
            with self.subTest(proof=proof):
                self.pair('Zing' + module, proof, 'theorem ' + proof,
                          *sites[0], more=sites[1:])

    def test_keystone_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Each group starts from the complete, unmodified kwLaw closure.
        for owner, consumer, sites in (
            ('kwFind', 'kwFindOk', (
                ('(f n)', '(f (succ n))'), ('(beq j n)', 'yes'),
                ('(succ n) j', 'n j'), ('(succ n) j', '(succ n) n'))),
            ('KwLeast', 'kfiEnd', (
                ('Le j n', 'Lt j n'), ('KwClear f j', 'KwClear f n'),
                ('Same (f j) no', 'Same (f n) no'))),
            ('kwRun', 'kwSame', (
                ('(g h)', '(g (succ h))'), ('one x', 'two x'))),
            ('KwEdge', 'kwSame', (('(g i u)', '(s u)'),)),
            ('KwSame', 'kwSame', (
                ('Le i j', 'Lt i j'), ('spRun s i c', 'spRun s j c'))),
            ('KwExact', 'kwExact', (
                ('gvAfter s c j', 'gvAfter s c n'), ('kwRun g c n', 'kwRun g c j'),
                ('Lt j m', 'Le j m'))),
        ):
            with self.subTest(owner=owner):
                self.pair('KeystoneProof', 'kwLaw', owner, *sites[0], more=sites[1:],
                          reject=consumer)

    def test_keystone_timing(self):
        (self.work / 'ElfPayload.form').touch()
        # Factor the actual time operand before cutting. Check both the full
        # law and its scalar wiring so rejection need not normalize RAM.
        for module, owner, context, arg, new in (
            ('Base', 'kwJudge', 'boot @ (gvAfter', 'h', 'zero'),
            ('Base', 'kwJudge', 'send) boot @)', 'h', 'succ h'),
            ('Base', 'kwSteps', 'boot @)', 'h', 'zero'),
            ('Base', 'kwSteps', 'boot @)', 'h', 'succ h'),
            ('Edge', 'theorem kwActive', 'boot @) dev', 'i', 'zero'),
            ('Proof', 'theorem kwLaw', 'let j := kwFind f @', 'n', 'succ n'),
            ('Proof', 'theorem kwLaw', '(kwActive d l dev send boot) @', 'n', 'zero'),
        ):
            with self.subTest(owner=owner, context=context, new=new):
                path = self.work / f'Keystone{module}.form'
                source = path.read_text()
                prefix = owner if owner.startswith('theorem ') else 'def ' + owner
                [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                          if d.startswith(prefix + ' ')]
                site = context.replace('@', arg)
                self.assertEqual(decl.count(site), 1)
                helper = f'def kwcArg ({arg} : Nat) : Nat := {arg}\n\n'
                wired = decl.replace(site, context.replace('@', f'(kwcArg {arg})'))
                path.write_text(source.replace(decl, helper + wired))
                try:
                    self.pair('KeystoneProof', 'kwLaw', 'kwcArg', ':= ' + arg,
                              ':= ' + new, factory=('', arg))
                finally:
                    path.write_text(source)

    def test_keystone_search(self):
        (self.work / 'ElfPayload.form').touch()
        # Only issue one refuses. The cut excludes the horizon and remains
        # fixed after refusal even when subsequent issues would pass.
        for horizon, expected, old, new in (
            ('one', 'one', '(succ n) j', 'n j'),
            ('two', 'one', '(f n)', '(f zero)'),
            ('four', 'one', '(beq j n)', 'yes'),
        ):
            with self.subTest(horizon=horizon):
                (self.work / 'Kwc.form').write_text(
                    'import KeystoneBase\n\n'
                    'def kwcPass (i : Nat) : Bit := pick Bit (beq i one) no yes\n\n'
                    f'theorem kwcCut : Eq Nat (kwFind kwcPass {horizon}) {expected} by term\n'
                    f'  eq_refl {expected}\n')
                self.pair('Kwc', 'kwcCut', 'kwFind', old, new)

    def test_kestrel_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof in (('KestrelProof', 'kcTrack'), ('KestrelLock', 'kcHeld')):
            with self.subTest(proof=proof):
                cut = self.cut.replace('visit("InstalledKernel")', f'visit("{module}")')
                headers = 'need["geHeaders"]=need["geMagic"]=1'
                self.assertEqual(cut.count(headers), 1)
                cut = cut.replace(headers, '{}')
                for page in self.work.glob('BodySlice*.form'):
                    page.unlink()
                imports = subprocess.check_output(['awk', '-v', 'root=kernel', '-v',
                                                   'required=' + proof, cut], cwd=self.work, text=True)
                root = self.work / 'Control.form'
                root.write_text(imports)

                def check():
                    return subprocess.run([ROOT / 'form', '--check', root.name], cwd=self.work,
                                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                          text=True, timeout=30)

                clean = check()
                self.assertEqual(clean.returncode, 0, clean.stdout)
                self.assertIn(f'checked {proof} by term', clean.stdout)

    def test_kestrel_operands(self):
        (self.work / 'ElfPayload.form').touch()
        # Expose one real operand at a time so mismatches fail symbolically,
        # before normalizing the boot trace. Keep the full consuming root.
        for module, owner, sites in (
            ('Base', 'KcKey', (
                ('gvAfter s boot @', 'n h', 'n', 'h'), ('add i @', 't i', 't', 'i'),
                ('boot n @ c', 't n', 't', 'n'), ('gvAfter s c @', 't i', 't', 'i'),
                ('(r @)', '', 'four', 'three'), ('aiBase @', 'u h', 'u', 'h'))),
            ('Base', 'KcApproved', (('boot h @ a', '', 'yes', 'no'),)),
            ('Base', 'KcDenied', (
                ('boot h @ a', '', 'yes', 'no'), ('boot h) @', '', 'no', 'yes'),
                ('send boot @)', 'h', 'h', 'succ h'))),
            ('Base', 'KcWriter', (
                ('boot @)', 'h', 'h', 'zero'), ('gvTry tag src @', 'dst src', 'dst', 'src'),
                ('boot h u @', 'dst src', 'dst', 'src'))),
            ('Base', 'KcChange', (
                ('boot @;', 'start', 'start', 'zero'), ('hkNext s c @', 'u len', 'u', 'len'),
                ('add j @', 'start', 'start', 'zero'), ('send boot @ u', 'h j', 'h', 'j'))),
            ('Proof', 'theorem kcTrack', (
                ('ksUseTime s boot @', 'start len', 'start', 'len'),
                ('kcLater s probe boot @', 'start', 'start', 'zero'))),
            ('Lock', 'theorem kcHeld', (('let b := gaRam boot @', 'u n', 'u', 'n'),)),
            ('Proof', 'theorem kcStamp', (('let u := add a @', 'z k', 'z', 'k'),)),
            ('Base', 'KcFree', (('Lt h @', 'n', 'n', 'succ n'), ('boot h @', 'u h', 'u', 'h'))),
            ('Lock', 'KcHeld', (
                ('kwFind f @', 'n', 'n', 'succ n'), ('kwRun g boot @', 'n j', 'n', 'j'),
                ('gvAfter s boot @) u))', 'j n', 'j', 'n'), ('boot n) @', 'u n', 'u', 'n'))),
            ('Lock', 'theorem kcCut', (
                ('GvAbort (gvAfter s c @', 'j n', 'j', 'n'),
                ('kcState (gvAfter s c @', 'j', 'j', 'succ j'),
                ('and_right I F later lt)) @', 'u j', 'u', 'j'))),
        ):
            root, proof = (('KestrelLock', 'kcHeld') if module == 'Lock' or owner == 'KcFree'
                           else ('KestrelProof', 'kcTrack'))
            path = self.work / f'Kestrel{module}.form'
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(owner=owner, context=context, old=old):
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    kind = 'Bit' if old in ('yes', 'no') else 'Nat'
                    params = f' ({args} : {kind})' if args else ''
                    helper = f'def kcxArg{params} : {kind} := {old}\n\n'
                    call = f'(kcxArg {args})' if args else 'kcxArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair(root, proof, 'kcxArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_keys_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Cut the complete theorem closure with one operand factored out.
        # Check the operand symbolically before reducing the boot trace.
        for module, owner, sites in (
            ('Base', 'ksAny', (('orB (f @)', 'j', 'j', 'succ j'),)),
            ('Base', 'ksCover', (
                ('r @)', '', 'four', 'three'), ('r @)', '', 'three', 'four'),
                ('(r three) @ a', 'dir', 'dir', 'no'))),
            ('Base', 'ksStamp', (
                ('kvProof l s boot c @', 't i', 't', 'i'),
                ('ksCover c @ a', 'dir', 'dir', 'yes'),
                ('klPins s c t @', 'i', 'i', 'zero'),
                ('klPins s c t i a @', 'k', 'k', 'zero'))),
            ('Base', 'ksAge', (
                ('natSub @ n', 'h n', 'h', 'n'), ('gvAfter s boot @', 'n h', 'n', 'h'))),
            ('Base', 'ksTry', (
                ('ksAge s boot h @', 'n h', 'n', 'h'), ('gvAfter s boot @', 'n h', 'n', 'h'),
                ('natSub h n) @', 't n', 't', 'n'))),
            ('Base', 'ksSeek', (
                ('boot @ dir', 'h', 'h', 'succ h'), ('boot h @ a', 'dir', 'dir', 'no'),
                ('dir a k) @', 'h', 'h', 'succ h'))),
            ('Base', 'KsLast', (
                ('Holds (f @)', 'n h', 'n', 'h'), ('Lt n @ ->', 'j h', 'j', 'h'),
                ('Same (f j) @', '', 'no', 'yes'))),
            ('Last', 'theorem ksLast', (('yesK : Holds (f k)) => out @', 'k', 'k', 'zero'),)),
            ('Proof', 'theorem ksLaw', (
                ('ksLast f @ hit', 'h', 'h', 'succ h'), ('ksAge s boot h @', 'n h', 'n', 'h'),
                ('ksTryAt l s boot h @', 'dir', 'dir', 'yes'))),
            ('Use', 'KsCurrent', (
                ('r @)', '', 'four', 'three'), ('KlSpan s probe c t @', 'i t', 'i', 't'))),
            ('Use', 'KsConsume', (
                ('gvAfter s boot @', 'h', 'h', 'succ h'), ('boot h) @ a', 'dir', 'dir', 'no'))),
            ('Consume', 'theorem ksConsume', (
                ('let u := gvAfter s boot @', 'h', 'h', 'zero'),
                ('ksLaw l s boot h @', 'dir', 'dir', 'yes'), ('ksUseTime s c t @', 'i t', 'i', 't'),
                ('kvTicket d l plan dev send boot @', 'n h', 'n', 'h'))),
        ):
            root, proof = (('KeysConsume', 'ksConsume') if module in ('Use', 'Consume')
                           else ('KeysProof', 'ksLaw'))
            path = self.work / f'Keys{module}.form'
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(owner=owner, context=context, old=old):
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    kind = 'Bit' if old in ('dir', 'no') else 'Nat'
                    params = f' ({args} : {kind})' if args else ''
                    helper = f'def ksArg{params} : {kind} := {old}\n\n'
                    call = f'(ksArg {args})' if args else 'ksArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair(root, proof, 'ksArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_keyway_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Retain kyIssue and both branches. Check symbolic operands before
        # a disagreement can unfold the entire execution prefix.
        for module, owner, sites in (
            ('Base', 'kyPermit', (
                ('kvRoot u dir @ k', 'a k', 'a', 'k'), ('kvRoot u dir a @', 'k a', 'k', 'a'),
                ('knTouch @ k', 'a k', 'a', 'k'), ('knTouch a @', 'k', 'k', 'zero'),
                ('boot @ dir', 'h', 'h', 'succ h'), ('dir @ k) yes', 'a k', 'a', 'k'),
                ('dir a @) yes', 'k a', 'k', 'a'), ('k) @)', '', 'yes', 'no'))),
            ('Base', 'KyAll', (
                ('good no @', 'src dst', 'src', 'dst'), ('good yes @', 'dst src', 'dst', 'src'),
                ('good @ src', '', 'no', 'yes'), ('good @ dst', '', 'yes', 'no'))),
            ('Base', 'KyFail', (
                ('bad no @', 'src dst', 'src', 'dst'), ('bad yes @', 'dst src', 'dst', 'src'))),
            ('Sides', 'theorem kyBoth', (
                ('get no src @', 'r w', 'r', 'w'), ('get yes dst @', 'w r', 'w', 'r'))),
            ('Weak', 'theorem kyWCan', (
                ('kjsL (guPermit l kvRoot e w @', 'a k', 'a', 'k'),)),
            ('Miss', 'theorem kyBad', (
                ('let x := ksSeek l s boot @', 'h', 'h', 'zero'), ('let t := knTouch @', 'a k', 'a', 'k'))),
            ('Proof', 'theorem kyGood', (
                ('kyPay d l plan dev send boot @', 'h', 'h', 'zero'), ('use dir @ k pos', 'a k', 'a', 'k'))),
            ('Proof', 'theorem kyTest', (
                ('kyStock l s boot @', 'h', 'h', 'zero'), ('kyBad l s boot @', 'h', 'h', 'succ h'))),
            ('Proof', 'theorem kyIssue', (
                ('gvAfter s boot @', 'h', 'h', 'zero'), ('kyTest d l plan dev send boot @', 'h', 'h', 'succ h'))),
        ):
            path = self.work / f'Keyway{module}.form'
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(owner=owner, context=context, old=old):
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    params = f' ({args} : Nat)' if args else ''
                    kind = 'Bit' if old in ('yes', 'no') else 'Nat'
                    helper = f'def kyArg{params} : {kind} := {old}\n\n'
                    call = f'(kyArg {args})' if args else 'kyArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair('KeywayProof', 'kyIssue', 'kyArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_kilt_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Keep the complete klAll closure. Measure each operand on a symbolic
        # wire before a mismatch can force reduction of the machine trace.
        for module, owner, sites in (
            ('Base', 'klRead', (
                ('beq @ (rcRead no)', 'pc', 'pc', 'succ pc'),
                ('beq @ (rcRead yes)', 'pc', 'pc', 'zero'))),
            ('Base', 'klWhen', (
                ('add g @', '', 'ib38', 'ib40'), ('add g @', '', 'ib40', 'ib38'),
                ('beq x @', 'p g', 'p', 'g'), ('srLoad m @ eight', 'a p', 'a', 'p'))),
            ('Base', 'klAudit', (
                ('add g @', '', 'ib38', 'ib40'), ('kvRoot key p @', 'a p', 'a', 'p'))),
            ('Audit', 'theorem klSample', (
                ('klAudit e @ key', 'g key', 'g', 'key'), ('slot : Eq Nat (srLoad (gaRam v) (add g @', '', 'ib38', 'ib40'))),
            ('Base', 'klLive', (
                ('klSeat e @ p', 'key p', 'key', 'p'), ('kvRoot key @ a', 'p key', 'p', 'key'),
                ('gaRam e) @ eight', 'a key', 'a', 'key'))),
            ('Base', 'klPage', (
                ('gvAfter s c @', 't i', 't', 'i'), ('dir p) @', 't i', 't', 'i'),
                ('key p) @', 'i', '(succ i)', 'i'))),
            ('Live', 'theorem klChecks', (
                ('kvClear s c a @', 't i', 't', 'i'), ('kvClear s e b @', 'i', '(succ i)', 'i'))),
            ('Base', 'klPins', (
                ('add a @', 'z', 'z', 'zero'), ('klPage s c t @', 'i t', 'i', 't'))),
            ('Bytes', 'theorem klPin', (
                ('add a @', 'b', 'b', 'succ b'), ('k ok @ lt', 'z k', 'z', 'k'))),
            ('Proof', 'theorem klAll', (
                ('add @ z', 'a k', 'a', 'k'), ('klPin s c t @', 'i t', 'i', 't'))),
        ):
            path = self.work / f'Kilt{module}.form'
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(owner=owner, context=context, old=old):
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    params = f' ({args} : Nat)' if args else ''
                    helper = f'def klArg{params} : Nat := {old}\n\n'
                    call = f'(klArg {args})' if args else 'klArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair('KiltProof', 'klAll', 'klArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_kiva_controls(self):
        (self.work / 'ElfPayload.form').touch()

        self.pair("KivaProof", "kvTicket", "kvAll", "andB prefix (f i)",
                  "andB prefix (f (succ i))", reject="kvAt")
        # Check each operand in situ, then reject its replacement on the
        # symbolic wire before conversion can expand the machine state.
        for module, owner, sites in (
            ('Base', 'kvProof', (
                ('gePC l) @)', 'boot c', 'c', 'boot'),
                ('kvText l @ c', 'boot c', 'boot', 'c'),
                ('kvReady @)', 't', 't', 'succ t'),
                ('kvExit s c @', 't', 't', 'zero'))),
            ('Base', 'kvEvery', (('gvAfter s c @', 'i', 'i', 'succ i'),)),
            ('Base', 'kvHead', (
                ('qzZone @', 'j', 'j', 'succ j'), ('ip j r @ w', 'm w', 'm', 'w'),
                ('beq (r @)', '', 'three', 'four'), ('three) @', '', 'zero', 'one'))),
            ('Base', 'kvReady', (
                ('kvPc c) @', 'pc', 'rdTake', 'zero'), ('gaRam c)) @', '', 'yes', 'no'))),
            ('Base', 'kvExit', (
                ('gvAfter s c @', 't', 't', 'succ t'), ('qzIn @)', 't', 't', 'zero'),
                ('kvRegs e @', '', 'zero', 'one'), ('zero) @', '', 'one', 'zero'))),
            ('Proof', 'theorem kvTicket', (
                ('kvRead l s @ c', 'boot c', 'boot', 'c'),
                ('boot @ t j', 'n t', 'n', 't'), ('boot n @ j', 'n t', 't', 'n'))),
            ('Low', 'theorem kvHealthy', (
                ('kvSeen s c t stop v @', 'k t', 'k', 't'), ('clear @ tick', 'k t', 'k', 't'))),
            ('Low', 'theorem kvPages', (
                ('nope : done @', '', 'zero', 'one'), ('empty : Eq Nat (r three) @', '', 'zero', 'one'),
                ('done @ later', '', 'one', 'zero'), ('kvExact s c @', 't', 't', 'succ t'))),
            ('Low', 'KvPages', (
                ('leb (r @)', '', 'two', 'three'), ('axRange (r @)', '', 'four', 'three'),
                ('ls r w) (r @)', '', 'four', 'three'), ('(r four) (r @)) (KvReturn', '', 'three', 'zero'))),
            ('Replay', 'theorem kvMake', (
                ('kvText l boot @', 'boot c', 'c', 'boot'), ('qzIn (gvAfter s c @', 'i', 'i', 'succ i'),
                ('kvReady (gvAfter s c @', 'i', 'i', 'zero'), ('kvExit s c @;', 't', 't', 'succ t'))),
        ):
            root, proof = ('KivaReplay', 'kvMake') if module == 'Replay' else ('KivaProof', 'kvTicket')
            path = self.work / f'Kiva{module}.form'
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(owner=owner, context=context):
                    site = context.replace('@', old)
                    # Abstract the allocator address to avoid reducing its large numeral.
                    if args == 'pc':
                        context, old = context.replace('@', '(kvArg rdTake)'), 'pc'
                    self.assertEqual(decl.count(site), 1, site)
                    kind = {'boot c': 'SpConfig', 'm w': 'SpMap'}.get(args, 'Nat')
                    if old == 'yes':
                        kind = 'Bit'
                    params = f' ({args} : {kind})' if args else ''
                    helper = f'def kvArg{params} : {kind} := {old}\n\n'
                    call = f'(kvArg {args})' if args else 'kvArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair(root, proof, 'kvArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_keen_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Factor each actual operand before checking the entire proof closure.
        # A symbolic wire failure avoids normalizing the machine on mismatch.
        for module, proof, owner, sites in (
            ('KeenAgree', 'keOK', 'keTest', (
                ('beq @ (gxPublic', 'key p', 'key', 'p'),
                ('beq @ (awNoCreate', 'a key', 'a', 'key'),
                ('beq @ (srLoad', 'y a', 'y', 'a'),
                ('gmRead h) @', 'p a', 'p', 'a'),
                ('srLoad h @ eight', 'a p', 'a', 'p'),
                ('srLoad h a @', '', 'eight', 'seven'))),
            ('KeenFrame', 'kePhysAll', 'kePhys', (
                ('alLit y) @', 'i', 'i', 'zero'), ('alLit y) @', 'i', 'i', 'succ i'))),
            ('KeenSample', 'keLog', 'theorem keLog', (
                ('qmEvidence s c @ E', 'n', 'n', 'succ n'),
                ('a @ proof look', 'm t', 'm', 't'),
                ('fresh @ proof', 'm t', 't', 'm'))),
            ('KeenChange', 'keAlter', 'KeAlter', (
                ('QdNe @ now', 'key p', 'key', 'p'), ('QdNe @ pos', 'a key', 'a', 'key'),
                ('n key p @', 'm t', 'm', 't'), ('n @ a', 'm t', 't', 'm'),
                ('n t @', 'a p', 'a', 'p'))),
            # Even if restored at n, report the first failure j, not the endpoint.
            ('KeenRun', 'keRun', 'KeRun', (
                ('srLoad @ a', 'm t', 't', 'm'), ('test @ e', 'n', '(succ n)', 'n'),
                ('(succ n) @)', 'j n', 'j', 'n'), ('Lt i @', 'j n', 'j', 'n'),
                ('gvAfter s e @', 'i n', 'i', 'n'), ('Le @ n', 'j n', 'j', 'n'),
                ('add @ b', 'j n', 'j', 'n'), ('add @ b', 'j', 'j', 'succ j'))),
            ('KeenRun', 'kePage', 'KePage', (
                ('p a @ t ->', 'm t', 'm', 't'), ('p a m @ n', 'm t', 't', 'm'),
                ('e @ root', 'b n', 'b', 'n'), ('m t @)', 'n', 'n', 'zero'))),
        ):
            path = self.work / (('KeenBase' if not owner.startswith('theorem ') else module) + '.form')
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(proof=proof, context=context):
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    kind = 'SpMap' if args == 'm t' else 'Nat'
                    domain = kind
                    params = f' ({args} : {domain})' if args else ''
                    helper = f'def keArg{params} : {kind} := {old}\n\n'
                    call = f'(keArg {args})' if args else 'keArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair(module, proof, 'keArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)

    def test_kite_controls(self):
        # Skip only the absent generated import. No payload declarations are supplied.
        self.cut = self.cut.replace('visit(substr(line,8))',
                                    'if (substr(line,8)!="ElfPayload") visit(substr(line,8))')
        # Factor an actual argument out of its declaration, then use the existing
        # symbolic wire check before conversion can unfold the entire machine.
        for module, proof, owner, sites in (
            ('KiteDone', 'krDone', 'KrDone', (
                ('let tick := @;', 't n', 'succ (add t n)', 'add t n'),
                ('JwResult i d dev send boot tick @ slot', 'j', '(succ j)', 'j'),
                ('(v eight) (r @)', '', 'eight', 'seven'))),
            ('KiteDone', 'krDone', 'theorem krDone', (
                ('addOn e @ ex', 't', 't', 'succ t'),
                ('edge @ ls v store', 'tick', 'tick', 'succ tick'))),
            ('KiteProof', 'krBind', 'theorem krBind', (
                ('close @ qjPlain', '', 'no', 'yes'),
                ('close @ later', '', 'yes', 'no'))),
            ('KiteUse', 'krUse', 'theorem krUse', (
                ('bind @ c', 't n', 't', 'n'), ('let t := @;', 'n', 'add four n', 'add three n'))),
            ('KiteLater', 'krLater', 'theorem krLater', (
                ('kpFrom l d dev send boot n c e t @ (ryWrite r)', 'w r', '(w four)', '(r four)'),
                ('(r four) (r @) at', '', 'three', 'four'))),
            ('KiteBundle', 'krBundle', 'KrVerify', (
                ('JwEnd i d dev send boot @ slot', 'pc', '(succ (jrNext pc))', '(jrNext pc)'),
                ('KrUse i d plan dev send boot @ ld', 'pc', 'pc', 'succ pc'))),
            ('KeepRun', 'kpFrom', 'KpFrom', (
                ('len root @)', 'i', 'i', 'succ i'), ('len @)', 'h', 'h', 'succ h'))),
            ('KeepScan', 'kpScan', 'theorem kpScan', (
                ('Lt j h -> bad @;', 'j h', 'j', 'h'),
                ('@ -> bad i', '', 'no', 'yes'))),
        ):
            path = self.work / (('KiteBase' if owner == 'KrDone' else module) + '.form')
            source = path.read_text()
            prefix = owner if owner.startswith('theorem ') else 'def ' + owner
            [decl] = [d for d in re.split(r'(?m)(?=^(?:def|theorem) )', source)
                      if d.startswith(prefix + ' ')]
            for context, args, old, new in sites:
                with self.subTest(proof=proof, context=context):
                    site = context.replace('@', old)
                    self.assertEqual(decl.count(site), 1, site)
                    kind = 'Bit' if old in ('yes', 'no') else 'Nat'
                    domain = 'SpMap' if args == 'w r' else 'Nat'
                    params = f' ({args} : {domain})' if args else ''
                    helper = f'def krArg{params} : {kind} := {old}\n\n'
                    call = f'(krArg {args})' if args else 'krArg'
                    wired = decl.replace(site, context.replace('@', call))
                    path.write_text(source.replace(decl, helper + wired))
                    try:
                        self.pair(module, proof, 'krArg', ':= ' + old, ':= ' + new,
                                  factory=('', old))
                    finally:
                        path.write_text(source)
        self.pair('KeelSafety', 'kjSafety', 'KjOffer',
                  'a k -> Same (kjCover allow b n dir a k) no',
                  'a k -> Same (kjCover allow b n dir a k) yes',
                  more=(('ib08 seven)', 'ib08 six)'),))

    def test_keel_controls(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, sites in (
            ('KeelMode', 'kjDenied', 'kjMode', (
                ('dir allow yes', 'allow dir yes'), ('dir allow yes', 'dir allow no'))),
            ('KeelWhole', 'kjWhole', 'KjFits', (
                ('Le base a', 'Le a base'), ('add a k', 'add a len'))),
            ('KeelBelow', 'kjBelow', 'KjEdge', (
                ('Lt i k', 'Lt k i'), ('add a i', 'add a (succ i)'),
                ('Lt j i', 'Lt j (succ i)'))),
            ('KeelUnique', 'kjUnique', 'theorem kjUnique', (
                ('i j a1 a2', 'i j a2 a1'), ('j i a2 a1', 'j i a1 a2'))),
            ('KeelReadWrite', 'kjBothOk', 'kjBoth', (
                ('no src', 'yes src'), ('yes dst', 'no dst'),
                ('no src', 'no dst'), ('yes dst', 'yes src'),
                ('meRead t k', 'meWrite t k'), ('meWrite t k', 'meRead t k'))),
            ('KeelSixteen', 'kjSixteen', 'theorem kjSixteen', (
                ('ib09) ib08 seven by', 'ib08) ib08 seven by'), ('ib08 seven by', 'ib08 six by'))),
            ('QuartzLost', 'qmLost', 'theorem qmLost', (
                ('dir y weak', '(ryWrite r) y weak'),)),
            ('QuartzProof', 'kjRight', 'theorem kjRight', (
                ('w dir weak p', 'w (ryWrite r) weak p'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], more=sites[1:])

    def test_knot_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # The factory interpolates the result as a single Eq argument.
        bus = self.work / "GlobalBus.form"
        sig = "(f : GxPublic T) : SpConfig -> T :="
        bus.write_text(bus.read_text().replace(sig, "(f : GxPublic T) : (SpConfig -> T) :="))
        # Abstract expensive dependencies only after checking the original root.
        # quay_factory reinstantiates each lifted body with the real operands.
        factories = {
            'knTouch': ('(avTest : Nat -> Nat -> Bit) (andB : Bit -> Bit -> Bit) '
                        '(asTop asFloor : Nat) (add : Nat -> Nat -> Nat)',
                        'andB (avTest a asTop) (avTest asFloor (add a k))'),
            'KnHit': ('(Lt : Nat -> Nat -> Prop) (KnUser : Nat -> Prop) (add : Nat -> Nat -> Nat)',
                      'forall (P : Prop), (forall (i : Nat), Lt i k -> KnUser (add a i) -> P) -> P'),
            'gxCan': ('(isZero : Nat -> Bit)', 'pick Bit (isZero n) yes (p c w a n)'),
            'knGate': ('(knTouch : Nat -> Nat -> Bit) '
                       '(kjCover : Bit -> Nat -> Nat -> Bit -> Nat -> Nat -> Bit)',
                       'pick Bit (knTouch a k) (kjCover allow base len dir a k) yes'),
            'knLimit': ('(andB : Bit -> Bit -> Bit) '
                        '(knGate : Bit -> Nat -> Nat -> Bit -> Nat -> Nat -> Bit)',
                        'fun (c : SpConfig) (dir : Bit) (a k : Nat) => '
                        'andB (knGate allow base len dir a k) (p c dir a k)'),
            'QmMiss': ('(gmQuery : Nat -> AvMem -> Ao) (gmPeek : LoView -> SpMap -> AvMem) '
                       '(gaRam : SpConfig -> SpMap) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
                       '(aiBase : Nat -> Nat) (add : Nat -> Nat -> Nat) (apGrant : Ao -> Bit -> Nat -> Bit) '
                       '(AbBytes : Ao -> Bit -> Nat -> Nat -> Prop) '
                       '(QmCause : SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Nat -> Bit -> Nat -> Prop)',
                       'let h := gaRam (gvAfter s c n); let q := gmQuery now (gmPeek guView h); '
                       'forall (P : Prop), (forall (i : Nat), Lt i k -> AbBytes q w a i -> '
                       'Same (apGrant q w (aiBase (add a i))) no -> '
                       'QmCause s probe c n old now w (aiBase (add a i)) -> P) -> P'),
            'gxPublic': ('',
                         'spconfigRec (fun (c : SpConfig) => T) '
                         '(fun (pc : Nat) (stack : NList) (s : SpState) (stop bad : Bit) => '
                         'spstateRec (fun (u : SpState) => T) (fun (r m w : SpMap) => f pc stack r w) s)'),
            'QpSuffix': ('(natSub : Nat -> Nat -> Nat) (gvAfter : SpStep -> SpConfig -> Nat -> SpConfig)',
                         'let gap := natSub n k; And (Eq Nat n (add gap k)) '
                         '(Eq SpConfig (gvAfter s e gap) (gvAfter s c n))'),
            'GvAt': ('(GvStopped : SpConfig -> SpTick -> Prop)',
                     'And (Holds test -> Eq SpTick paid free) (Same test no -> GvStopped c paid)'),
        }
        for module, proof, owner, sites in (
            ('KnotApart', 'knApart', 'knTouch', (
                ('a asTop', '(succ a) asTop'), ('asFloor (add', '(succ asFloor) (add'),
                ('(add a k)', 'a'), ('(add a k)', '(succ (add a k))'))),
            ('KnotHit', 'knHit', 'KnHit', (('Lt i k', 'Lt i a'), ('add a i', 'add a k'))),
            ('KnotIdle', 'knIdle', 'gxCan', (('isZero n', 'isZero a'), (') yes (p', ') no (p'))),
            ('KnotKernel', 'knKernel', 'knGate', (
                ('a k) yes', 'a k) no'), ('allow base len dir', 'allow len base dir'))),
            ('KnotGrant', 'knlLink', 'knLimit', (
                ('(p c dir a k)', 'yes'), ('p c dir a k', 'p c dir k a'), ('p c dir', 'p c allow'))),
            ('KnotGrant', 'knGrant', 'QmMiss', (
                ('AbBytes q w a i', 'AbBytes q w a k'), ('n old now w', 'n now old w'))),
            ('KnotGrant', 'knGrant', 'gxPublic', (('stack r w', 'stack m w'),)),
            ('KnotResume', 'knResume', 'QpSuffix', (
                ('natSub n k', 'natSub k n'), ('s e gap', 's e n'), ('s c n', 's e n'))),
            ('KnotIssue', 'knTick', 'GvAt', (
                ('paid free)', 'paid paid)'), ('GvStopped c paid', 'GvStopped c free'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], factory=factories[owner], more=sites[1:])

    def test_keep_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Lift the costly policy predicates, retaining their real instantiation
        # in the checked closure and checking the wiring for arbitrary inputs.
        ctx = ('SiImage -> SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> '
               'GxPublic Nat -> Bit -> Nat -> Nat -> ')
        point = 'SiImage -> GxPublic Nat -> SpConfig -> Bit -> Nat -> Nat -> '
        side = 'Bit -> Nat -> Nat -> Prop'
        desc = 'forall (t : MeTag) (src dst k : Nat), Eq GvAsk q (gvTry t src dst k) -> '
        factories = {
            'knLimit': ('(andB : Bit -> Bit -> Bit) (knGate : Bit -> Nat -> Nat -> Bit -> Nat -> Nat -> Bit)',
                        'fun (c : SpConfig) (dir : Bit) (a k : Nat) => '
                        'andB (knGate allow base len dir a k) (p c dir a k)'),
            'KpLaw': (f'(KpPair KpNo : {ctx}GvAsk -> Prop) (KpOk : {point}GvAsk -> Prop) '
                      '(guPermit : SiImage -> GxPublic Nat -> SxPermit) '
                      '(knLimit : SxPermit -> Bit -> Nat -> Nat -> SxPermit) '
                      '(gvPass : SxPermit -> SpConfig -> GvAsk -> Bit) '
                      '(GvLegal : LoView -> GxPublic Nat -> SpConfig -> GvAsk -> Prop)',
                      'let q := probe e; let pass := gvPass (knLimit (guPermit l root) allow base len) e q; '
                      'And (KpPair l s probe c n old root allow base len q) '
                      '(And (Holds pass -> And (GvLegal guView root e q) (KpOk l root e allow base len q)) '
                      '(Same pass no -> KpNo l s probe c n old root allow base len q))'),
            'KpOk': (f'(KnGood : {point}{side})',
                     'let good := KnGood l root e allow base len; ' + desc +
                     'And (good no src (meRead t k)) (good yes dst (meWrite t k))'),
            'KpNo': (f'(KnBad : {ctx}{side})',
                     'let bad := KnBad l s probe c n old root allow base len; forall (P : Prop), (' + desc +
                     'Or (bad no src (meRead t k)) (bad yes dst (meWrite t k)) -> P) -> P'),
            'KpPair': (f'(KnSide : {ctx}{side})',
                       'let f := KnSide l s probe c n old root allow base len; ' + desc +
                       'And (f no src (meRead t k)) (f yes dst (meWrite t k))'),
        }
        cases = [
            ('KeepLaw', 'kpAt', 'KpLaw', [
                ('probe e;', 'probe c;'),
                ('GvLegal guView root e q', 'Holds pass'),
                ('Same pass no', 'Same pass yes')]),
            ('KeepYes', 'kpYes', 'KpOk', [
                ('gvTry t src dst k', 'gvTry t dst src k'),
                ('good no src', 'good yes src')]),
            ('KeepYes', 'kpyBits', 'theorem kpyBits', [
                ('gxPass p e t src dst', 'gxPass p e t dst src'),
                ('meWrite t k', 'meRead t k')]),
            ('KeepNo', 'kpNo', 'KpNo', [
                ('gvTry t src dst k', 'gvTry t src dst (succ k)'),
                ('Or (bad', 'And (bad'),
                ('bad yes dst', 'bad no dst')]),
            ('KeepNo', 'kpNo', 'theorem kpNo', [
                ('f t src dst k eq', 'f t dst src k eq')]),
            ('KeepStock', 'kpWeak', 'knLimit', [
                ('(p c dir a k)', 'yes'),
                ('p c dir a k', 'p c dir k a')]),
            ('KeepPair', 'kpPair', 'KpPair', [
                ('f no src', 'f no dst'),
                ('meRead t k', 'meWrite t k')]),
            ('KeepPair', 'kpmBoth', 'theorem kpmBoth', [
                ('sides yes dst w', 'sides yes dst r'),
                ('sides no src r', 'sides yes src r')]),
        ]
        for module, proof, owner, changes in cases:
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, *changes[0], factory=factories.get(owner), more=changes[1:])

    def test_juniper_controls(self):
        (self.work / 'ElfPayload.form').touch()
        # Keep image predicates symbolic so mismatches fail at the wire,
        # without normalizing the whole linked image or modular predecessor.
        point = '(JvFor : SeImage -> Nat -> Nat -> Nat -> Prop)'
        factories = {
            'JuBranch': ('(goJudge : Bit -> Nat -> Nat -> Nat -> Nat -> SpMap -> SpMap -> Bit) '
                         '(jrOut : Bit -> Bit -> Nat -> Nat -> Nat -> SpMap -> SpMap -> SpMap) '
                         '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                         '(JrMove : SpStep -> SpConfig -> SpConfig -> Nat -> Prop)',
                         'let g := goJudge same (goBool lit) slot target k r m; '
                         'let u := jrOut same lit slot k target r m; '
                         'JrMove s (eoCfg pc ls r m w) (eoCfg (jrTarget (jrCall pc) target g) ls u m w) four'),
            'Jg': ('(add : Nat -> Nat -> Nat)',
                   'Or (Eq Nat (add w k) n) (Le (add n ib18) (add w k))'),
            'JvHas': ('(JxAll : SeImage -> JxBook -> Prop)',
                      'forall (i : SeImage), JxAll i root -> JxAll i b'),
            'JvWant': (point + ' (qzZone : Nat -> Bit) '
                       '(JxSetup : SiImage -> Nat -> Bit -> Bit -> Nat -> Nat -> Nat -> Nat -> Nat -> Prop)',
                       'forall (pc : Nat) (ld md : Bit) (x y z slot k : Nat), '
                       'JxSetup (seLink gePC i) pc ld md x y z slot k -> Same (qzZone (jrNext pc)) no -> '
                       'JvFor i (succ (jrNext pc)) slot k -> P pc ld md x y z slot k'),
            'JvTest': ('(gePC : Nat) (seLink : Nat -> SeImage -> SiImage) (JrCheck : SiImage -> Nat -> Bit -> Bit -> Nat -> Nat -> Nat -> Prop) '
                       '(JxLand : SeImage -> Nat -> Nat -> Prop)',
                       'And (JrCheck (seLink gePC i) pc same lit slot k dst) (JxLand i dst a)'),
            'JvPoint': (point + ' (JxAll : SeImage -> JxBook -> Prop)',
                        'forall (i : SeImage), JxAll i root -> JvFor i pc slot k'),
        }
        for module, proof, owner, sites in (
            ('JunctionCheck', 'jqAfter', 'JuBranch', (
                ('slot target k', 'slot k target'), ('jrCall pc', 'jrCall target'))),
            ('JuniperReturn', 'juReturn', 'juSafe', (
                ('=> Bit) yes', '=> Bit) no'), ('ip j', 'ip (succ j)'),
                ('(ip j) word', '(ip j) (succ word)'))),
            ('JuniperReturn', 'juReturn', 'juRet', (
                ('yes no', 'yes yes'), ('eoCfg h l', 'eoCfg pc l'))),
            ('JuniperResults', 'juOut', 'juPop', (
                ('goReload slot', 'goReload k'), ('slot k r m)', 'slot k m r)'))),
            ('JuniperSlots', 'jgZero', 'Jg', (
                ('n ib18', 'n ib10'), ('add w k) n', 'add k w) n'))),
            ('JuniperWord', 'jwKeep', 'JuSplit', (
                ('a eight', 'a seven'), ('b eight', 'b seven'))),
            ('JuniperWord', 'juWord', 'juSave', (
                ('goSpill to', 'goSpill x'),)),
            ('JavelinPaths', 'jvLeft', 'JvHas', (
                ('i root', 'i b'), ('i b', 'i root'))),
            ('JavelinAsk', 'jvAsk', 'JvWant', (
                ('P pc ld md', 'P pc md ld'), ('P pc ld md x y z', 'P pc ld md y x z'),
                ('P pc ld md x y z', 'P pc ld md x z y'), ('succ (jrNext pc)', 'jrNext pc'),
                ('pc)) slot k', 'pc)) k slot'))),
            ('JavelinTest', 'jvGuard', 'JvTest', (
                ('same lit slot', 'lit same slot'), ('slot k dst', 'k slot dst'),
                ('JxLand i dst a', 'JxLand i pc a'), ('dst a)', 'dst (succ a))'))),
            ('JavelinRoute', 'jvWrite', 'JvPoint', (
                ('i pc slot', 'i (succ pc) slot'), ('i pc slot k', 'i pc k k'))),
            ('JavelinRoute', 'jvReturn', 'JvPoint', (
                ('i pc slot k', 'i pc k slot'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *sites[0], factory=factories.get(owner), more=sites[1:])

    def test_jetway_junction(self):
        (self.work / 'ElfPayload.form').touch()
        for module, proof, owner, sites in (
            ('Push', 'jqRoot', 'jqWorld', (
                ('w four', 'w three'), ('r four', 'r three'))),
            ('Move', 'jqWrite', 'jqRaw', (
                ('rzMove r', 'rzMove w'), ('jqWorld r w', 'jqWorld w r'))),
            ('Back', 'jqPop', 'jqRaw', (
                ('succ jqPc', 'succ (succ jqPc)'), ('ip ls r w', 'ip ls w r'))),
            ('Exec', 'jqRun', 'JqRun', (
                ('j ls (frPop', '(succ j) ls (frPop'),
                ('frPop r', 'r'), ('w)) two', 'w)) one'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Junction' + module, proof, owner, *sites[0], more=sites[1:])

    def test_jetway_consumers(self):
        (self.work / 'ElfPayload.form').touch()
        factories = {
            'JwCall': (
                '(gePC : Nat) '
                '(juArg : Nat -> Nat -> SpMap -> SpMap -> SpMap) '
                '(juCall : SpMap -> Nat -> Nat -> Nat -> Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(jpProbe : DdFetch -> GxDevice -> GxInterrupt -> GvProbe) '
                '(seLink : Nat -> SeImage -> SiImage) '
                '(sxSlot : Nat -> SpMap -> Nat) '
                '(siIp : Nat -> SiImage -> SpMap) '
                '(goAt : SpMap -> Nat -> Nat) '
                '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(And Or : Prop -> Prop -> Prop) '
                '(JwCheck : SeImage -> SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Nat -> Nat -> NList -> SpMap -> SpMap -> SpMap -> Bit -> Prop) '
                '(HqFault : SiImage -> DdFetch -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpConfig -> Nat -> Prop) '
                '(jpStep : DdFetch -> GxDevice -> GxInterrupt -> SpStep) '
                '(JrMove : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
                '(jrFrame : SpMap -> Nat -> Nat -> SpMap -> SpMap -> SpMap) '
                '(frPop : SpMap -> SpMap) '
                '(jrPush : SpMap -> Nat -> Nat -> SpMap -> SpMap -> SpMap)',
                '''let l := seLink gePC i;
  let s := jpStep d dev send;
  let ip := siIp gePC l;
  let a := juArg x k r m;
  let j := succ (succ pc);
  let u := jrFrame ip j k a m;
  let h := jrPush ip j k a m;
  let c := eoCfg pc ls r m w;
  let t := jqWorld u w;
  let v := frPop u;
  let e := eoCfg j ls v h t;
  And (JrMove s c (juCall ip pc x jqPc k ls r m w) two) (And (Eq Nat (goAt h (u seven)) (ip j))
    (Or (HqFault l d dev guOff send boot (add two n))
      (And (JrMove s c e four) (And (Eq Nat (t four) (goAt m (sxSlot x r)))
        (And (Eq Nat (sxSlot slot v) (sxSlot slot r)) (JwCheck i s (jpProbe d dev send) c (u seven) j slot k ls v h t value))))))'''),
            'JwStored': (
                '(gePC : Nat) '
                '(juConst : Nat -> Nat -> SpMap -> SpMap -> SpMap) '
                '(JuPair : SiImage -> Nat -> Nat -> Nat -> Nat -> Prop) '
                '(JuAway : Nat -> Nat -> Prop) '
                '(JrMove : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
                '(seLink : Nat -> SeImage -> SiImage) '
                '(sxSlot : Nat -> SpMap -> Nat) '
                '(goAt : SpMap -> Nat -> Nat) '
                '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(Or : Prop -> Prop -> Prop) '
                '(JwTest : SeImage -> SpStep -> Nat -> Nat -> Nat -> NList -> SpMap -> SpMap -> SpMap -> Bit -> Prop) '
                '(HqFault : SiImage -> DdFetch -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpConfig -> Nat -> Prop) '
                '(jpStep : DdFetch -> GxDevice -> GxInterrupt -> SpStep) '
                '(juSave : Nat -> Nat -> Nat -> SpMap -> SpMap -> SpMap)',
                '''let l := seLink gePC i;
  let s := jpStep d dev send;
  let j := succ (succ pc);
  forall (P : Prop), (forall (x to : Nat),
    let u := juConst x k r m;
    let h := juSave x to k r m;
    JuPair l pc x to k -> JuAway slot to ->
    JrMove s (eoCfg pc ls r m w) (eoCfg j ls u h w) two ->
    Eq Nat (goAt h (sxSlot slot u)) (goBool value) ->
    Or (HqFault l d dev guOff send boot (add two n)) (JwTest i s j slot k ls u h w value) -> P) -> P'''),
            'JwReturn': (
                '(gePC : Nat) '
                '(JuNear : SiImage -> Nat -> Nat -> Nat -> Prop) '
                '(swAdd : Nat -> Nat -> Nat) '
                '(siIp : Nat -> SiImage -> SpMap) '
                '(goAt : SpMap -> Nat -> Nat) '
                '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(And : Prop -> Prop -> Prop) '
                '(juSafe : SpMap -> NList -> Nat -> Bit) '
                '(juPop : Nat -> Nat -> SpMap -> SpMap -> SpMap) '
                '(JrMove : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
                '(juRet : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(juEnd : Nat -> Nat -> SpMap -> SpMap -> SpMap)',
                '''let j := succ (succ pc);
  let u := juPop slot k r m;
  let v := juEnd slot k r m;
  let good := juSafe (siIp gePC l) ls (goAt m (swAdd (r eight) eight));
  let out := pick SpConfig good (juRet j ls v m w) (spconfig j ls (spstate u m w) yes yes);
  And (JuNear l pc slot k) (And (JrMove s (eoCfg pc ls r m w) out three)
    (And (Eq Nat (u eight) (goAt m (r eight))) (And (Eq Nat (u zero) (goBool value)) (Eq Nat (v zero) (goBool value)))))'''),
        }
        for module, proof, owner, sites in (
            ('Alias', 'jwAlias', 'theorem jwAlias', (
                ('(v seven) ->', '(v eight) ->'), ('(ip j)', '(ip (succ j))'))),
            ('Lost', 'jwLost', 'JwClash', (
                ('four slotAddr', 'three slotAddr'), ('four slotAddr', 'four pushAddr'))),

            ('Call', 'jwCall', 'JwCall', (
                ('add two n', 'add one n'), ('c e four', 'c e three'),
                ('(u seven) j', '(v seven) j'), ('ls v h t value', 'ls v m t value'))),
            ('Store', 'jwStore', 'JwStored', (
                ('add two n', 'add three n'), ('ls u h w value', 'ls u m w value'))),
            ('Return', 'jwReturn', 'JwReturn', (
                ('yes yes', 'yes no'), ('out three', 'out two'),
                ('v zero', 'v one'), ('juRet j ls v', 'juRet j ls r'))),
        ):
            with self.subTest(proof=proof):
                self.pair('Jetway' + module, proof, owner, *sites[0],
                          factory=factories.get(owner), more=sites[1:])

    def test_jade_controls(self):
        # One checked symbolic closure per owner. Each mutation starts clean.
        (self.work / 'ElfPayload.form').touch()
        book = 'fun (P : JxDemand) (Q : JxTest) (R : Nat -> Nat -> Prop) (T : JxOther) => '
        factories = {
            'jxBoth': ('', book + 'And (l P Q R T) (r P Q R T)'),
            'jxAsk': ('', book + 'P pc ld md x y z slot k'),
            'jxIf': ('', book + 'Q pc same lit slot k dest'),
            'jxExtra': ('', book + 'T pc o rel x k'),
            'jxMark': ('', book + 'R pc a'),
            'JxSetup': ('(JrAt : SiImage -> Nat -> SoOp -> Nat -> Nat -> Prop)',
                        'And (JrStart l pc ld md x y z k) (JrAt l (jrNext pc) so_m slot k)'),
            'JyLoc': ('(PhWindow : SeImage -> SeImage -> Nat -> Nat -> Prop) '
                      '(siCount : Nat -> NList -> Nat)',
                      'And (PhWindow i (sePush s t) p a) (Eq Nat (siCount a (seBytes s)) b)'),
            'slabPair': ('(seAppend : SeImage -> SeImage -> SeImage)',
                         'slab (seAppend (slabImage l) (slabImage r)) '
                         '(sjConcat (slabPlan l) (slabPlan r)) (siJoin (slabText l) (slabText r)) '
                         '(lcAppend (slabFields l) (slabFields r))'),
            'JyRel': ('(sePlace : Nat -> SpMap -> SeSite -> SxSite)',
                      'forall (m : SpMap) (b : Nat), Eq SxSite (sePlace b m s) (sxOrd o (m (f b)) k (seBytes s))'),
        }
        for module, proof, owner, sites in (
            ('Books', 'jxPair', 'jxBoth', (
                ('(l P', '(r P'), ('(r P', '(l P'))),
            ('Books', 'jxLeaf', 'jxAsk', (
                ('ld md x', 'md ld x'), ('md x y z', 'md y x z'),
                ('md x y z', 'md x z y'), ('md x y z slot k', 'md x y z k slot'))),
            ('Start', 'jxAskAll', 'JxSetup', (
                ('jrNext pc', 'jrCall pc'), ('so_m slot', 'so_m x'),
                ('so_m slot', 'so_S slot'))),
            ('Test', 'jxCheck', 'jxIf', (
                ('same lit slot', 'lit same slot'), ('lit slot k dest', 'lit k slot dest'),
                ('lit slot k dest', 'lit slot k pc'), ('Q pc', 'Q (succ pc)'))),
            ('Test', 'jxRest', 'jxExtra', (
                ('rel x k', 'no x k'), ('rel x k', 'rel k x'))),
            ('Span', 'jxPage', 'JxLoc', (
                ('ewSites', 'ewSize'), ('ewSize', 'ewSites'),
                ('add p', 'add a'), ('add a', 'add p'))),
            ('Rise', 'jyLand', 'jxMark', (
                ('R pc a', 'R a pc'), ('R pc a', 'R pc (succ a)'))),
            ('Rise', 'jyLand', 'JyLoc', (
                ('p a)', '(succ p) a)'), ('siCount a', 'siCount b'))),
            ('Join', 'jxJoin', 'slabPair', (
                ('slabImage l', 'slabImage r'), ('slabImage r', 'slabImage l'))),
            ('Branch', 'jyVia', 'JyRel', (
                ('f b', 'f (succ b)'), ('m (f b)', 'm b'))),
            ('Row', 'jxBack', 'encRel32', (
                ('encNegative d', 'encNegative a'), ('d) ip a', 'd) (succ ip) a'))),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair('Jade' + module, proof, owner, *sites[0], factory=factories.get(owner),
                          more=sites[1:], reject='xbBack' if owner == 'encRel32' else None)

    def test_jet_controls(self):
        # No generated facts. Specialize symbolic dependencies back to their
        # actual definitions in the checked closure before mutating one site.
        (self.work / 'ElfPayload.form').touch()
        factories = {
            'JrStart': (
                '(JrAt : SiImage -> Nat -> SoOp -> Nat -> Nat -> Prop)',
                '''And (JrAt l pc so_S x k) (And (JrAt l (succ pc) (goLen ld) y k)
    (And (JrAt l (succ (succ pc)) (goMode md) z k) (JrAt l (jrCall pc) so_C wcPc k)))'''),
            'JrCheck': (
                '(JrAt : SiImage -> Nat -> SoOp -> Nat -> Nat -> Prop)',
                '''And (JrAt l pc so_k slot k) (And (JrAt l (succ pc) so_c (goBool lit) k)
    (And (JrAt l (succ (succ pc)) so_D zero k) (JrAt l (jrCall pc) (goBranch same) target k)))'''),
            'JrArgs': (
                '(goValue : Bit -> Nat -> SpMap -> SpMap -> Nat)',
                '''And (Eq Nat (u four) (goValue yes x r m)) (And (Eq Nat (u three) (goValue ld y r m))
    (And (Eq Nat (u two) (goValue md z r m))
      (And (Eq Nat (u eight) (r eight)) (Eq Nat (u seven) (swSub (r seven) eight)))))'''),
            'JpSites': (
                '(JrAt : SiImage -> Nat -> SoOp -> Nat -> Nat -> Prop)',
                '''And (JrStart l pc ld md x y z k) (JrAt l (jrNext pc) so_m slot k)'''),
            'jpFits': (
                '(andB : Bit -> Bit -> Bit) '
                '(goValue : Bit -> Nat -> SpMap -> SpMap -> Nat) '
                '(swBase : Nat) '
                '(avTest : Nat -> Nat -> Bit)',
                '''andB (avTest (r eight) swBase) (andB (avTest (goValue yes x r m) swBase)
    (andB (avTest (goValue ld y r m) swBase) (andB (avTest (goValue md z r m) swBase) (avTest (w four) swBase))))'''),
            'JpAt': (
                '(jpStep : DdFetch -> GxDevice -> GxInterrupt -> SpStep) '
                '(jpProbe : DdFetch -> GxDevice -> GxInterrupt -> GvProbe) '
                '(add : Nat -> Nat -> Nat) '
                '(siIp : Nat -> SiImage -> SpMap) '
                '(gePC : Nat) '
                '(goArguments : Bit -> Bit -> Nat -> Nat -> Nat -> Nat -> SpMap -> SpMap -> SpMap) '
                '(jrFrame jrPush : SpMap -> Nat -> Nat -> SpMap -> SpMap -> SpMap) '
                '(wzIn : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(jrNext : Nat -> Nat) '
                '(QjAnswer : SiImage -> SpStep -> GvProbe -> SpConfig -> (SpConfig -> Prop) -> SpMap -> Nat -> Nat -> Nat -> NList -> SpMap -> SpMap -> Prop) '
                '(HqEdge : DdFetch -> SiImage -> LrActions -> GxDevice -> GxInterrupt -> SpConfig -> Nat -> SpConfig -> SpConfig -> Prop) '
                '(HqFault : SiImage -> DdFetch -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpConfig -> Nat -> Prop) '
                '(GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
                '(JrMove : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
                '(JrArgs : Bit -> Bit -> Nat -> Nat -> Nat -> SpMap -> SpMap -> SpMap -> Prop) '
                '(jpABI : Bit -> Bit -> Nat -> Nat -> Nat -> SpMap -> SpMap -> SpMap -> Bit) '
                '(hkBase : SpMap -> Nat) '
                '(drTake drTop : Nat -> Nat) '
                '(JpLift : DdFetch -> SiImage -> GxDevice -> GxInterrupt -> SpConfig -> Nat -> SpConfig -> (SpConfig -> Prop) -> Nat -> Nat -> Nat -> Nat -> NList -> SpMap -> SpMap -> Prop) '
                '(HqBad : SpMap -> Nat -> SpMap -> SpMap -> SpMap -> Prop) '
                '(srLoad : SpMap -> Nat -> Nat -> Nat)',
                '''let ip := siIp gePC l;
  let s := jpStep d dev send;
  let probe := jpProbe d dev send;
  let t := add four n;
  let j := jrNext pc;
  let q := goArguments ld md x y z k r m;
  let u := jrFrame ip j k q m;
  let h := jrPush ip j k q m;
  let c := wzIn j ls u h w;
  let E := HqEdge d l plan dev send boot t c;
  let b := jpABI ld md x y z r m w;
  let a := hkBase u;
  let valid := And (Holds b) (And (QjAnswer l s probe c E ip (drTake a) (drTop a) j ls u w)
    (JpLift d l dev send boot t c E (drTop a) j slot k ls u w));
  let refusal := And (Same b no) (HqBad ip j u h w);
  let entry := Or (HqFault l d dev guOff send boot t) (And (GdLoaded gePC l c) (Or refusal valid));
  Or (HqFault l d dev guOff send boot n) (And (JrMove s boot c t) (And (JrArgs ld md x y z r m u)
    (And (Eq Nat (srLoad h (u seven) eight) (ip j)) entry)))'''),
            'JpDone': (
                '(jpStep : DdFetch -> GxDevice -> GxInterrupt -> SpStep) '
                '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(add : Nat -> Nat -> Nat) '
                '(goBool : Bit -> Nat) '
                '(JpTail : DdFetch -> SiImage -> GxDevice -> GxInterrupt -> SpConfig -> Nat -> Nat -> Nat -> Nat -> NList -> SpMap -> SpMap -> SpMap -> Bit -> Prop) '
                '(QjExit : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
                '(wjBelow : Nat -> Nat) '
                '(ib38 : Nat) '
                '(JrMove : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
                '(goSpill : Nat -> Nat -> SpMap -> SpMap -> SpMap)',
                '''let s := jpStep d dev send;
  forall (P : Prop), (forall (t : Nat) (v h : SpMap),
    let e := eoCfg j ls v h w;
    let store := goSpill slot k v h;
    E e -> QjExit s c e t -> JrMove s boot e (add t n) -> Eq Nat (v zero) (goBool value) ->
    Eq Nat (v eight) (r eight) -> Eq Nat (v seven) (add (wjBelow g) ib38) ->
    JpTail d l dev send boot (succ (add t n)) (succ j) slot k ls v store w value -> post t -> P) -> P'''),
            'JpReload': (
                '(JpStale : SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Nat -> Prop) '
                '(goAt : SpMap -> Nat -> Nat)',
                '''let b := goAt (gaRam (gvAfter s e n)) v;
  Or (Eq Nat b (goBool value)) (And (QdNe b (goBool value)) (JpStale s probe e n u v))'''),
            'JpChanged': (
                '(HkChanged : SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Prop)',
                '''forall (P : Prop), (forall (i : Nat), Lt i eight -> HkChanged s probe e n (add u i) -> P) -> P'''),
        }
        for module, proof, owner, changes in (
            ('JetEnter', 'jrEnter', 'JrStart', (
                ('so_S x k', 'so_S y k'), ('goLen ld', 'goLen md'),
                ('goMode md', 'goMode ld'), ('z k)', 'y k)'),
                ('so_C wcPc k', 'so_C wcPc x'), ('jrCall pc', 'jrNext pc'),
            )),
            ('JetBranch', 'jrChoose', 'JrCheck', (
                ('so_k slot k', 'so_k k slot'), ('so_c', 'so_k'),
                ('goBool lit', 'goBool same'), ('so_D zero k', 'so_D slot k'),
                ('goBranch same', 'goBranch lit'), ('target k)', 'slot k)'),
            )),
            ('JetJump', 'jrJump', 'jrTarget', (
                ('b target (succ pc)', 'b (succ pc) target'), ('succ pc', 'pc'),
            )),
            ('JetArgs', 'jrArgs', 'JrArgs', (
                ('u four', 'u three'), ('u three', 'u two'), ('u two', 'u four'),
            )),
            ('JetFields', 'jpFields', 'jpFits', (
                ('w four', 'w three'), ('r eight', 'r seven'), ('md z', 'md y'),
            )),
            ('JetFresh', 'jpRead', 'JpChanged', (
                ('Lt i eight', 'Lt i seven'), ('add u i', 'add n i'),
            )),
            ('JetFresh', 'jpRead', 'JpReload', (
                ('gvAfter s e n', 'gvAfter s e u'), ('e n u v', 'e n v u'),
            )),
            ('JetExit', 'jpLift', 'JpDone', (
                ('goSpill slot k', 'goSpill k slot'), ('add t n) ->', 'add n n) ->'),
                ('v zero', 'v one'), ('post t', 'post n'),
            )),
            ('JetProof', 'jpUse', 'JpSites', (
                ('so_m slot k', 'so_m k slot'), ('jrNext pc', 'jrCall pc'),
            )),
            ('JetProof', 'jpUse', 'JpAt', (
                ('drTake a', 'drTop a'), ('add four n', 'add three n'),
            )),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *changes[0], factories.get(owner), changes[1:])

    def test_jetty_controls(self):
        # InstalledDecoder imports the generated ELF even for symbolic runs.
        # Supply no declarations: any actual dependency must fail checking.
        (self.work / "ElfPayload.form").touch()
        factories = {
            'QjAnswer': (
                '(QjEnd : SpStep -> SpConfig -> (SpConfig -> Prop) -> Nat -> Nat -> NList -> SpMap -> SpMap -> Nat -> (Nat -> Prop) -> Prop) '
                '(HnPage : (SpConfig -> Prop) -> SpMap -> Nat -> Nat -> NList -> SpMap -> SpMap -> Nat -> Prop) '
                '(HnBad : (SpConfig -> Prop) -> SpMap -> Nat -> SpMap -> Prop) '
                '(axRange : Nat -> Nat -> Prop) '
                '(TrSpan : (Nat -> Prop) -> Nat -> Nat -> Prop) '
                '(QjLater : SiImage -> SpStep -> GvProbe -> SpConfig -> SpMap -> SpMap -> Nat -> Prop)',
                '''let finish := QjEnd s c E g j ls r w;
  let a := r four;
  let n := r three;
  let page := HnPage E ip g j ls r w;
  forall (P : Prop), (HnBad E ip b w -> P) -> (finish zero qjPlain -> P) ->
    (Holds (leb (r two) one) -> Eq Nat n zero -> finish one qjPlain -> P) ->
    (Holds (leb (r two) one) -> Lt zero n -> axRange a n -> TrSpan page a n ->
      finish one (QjLater l s probe c r w) -> P) -> P'''),
            'QjEnd': (
                '(eoCfg : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(QjExit : SpStep -> SpConfig -> SpConfig -> Nat -> Prop) '
                '(wjBelow : Nat -> Nat)',
                '''forall (P : Prop),
  (forall (k : Nat) (v h : SpMap),
    let e := eoCfg j ls v h w;
    E e -> QjExit s c e k -> Eq Nat (v zero) x -> Eq Nat (v eight) (r eight) ->
    Eq Nat (v seven) (add (wjBelow g) ib38) -> post k -> P) -> P'''),
            'QjLater': (
                '(QmVerdict : SiImage -> SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Bit -> Nat -> Nat -> GxPublic Nat -> Prop) '
                '(ryWrite : SpMap -> Bit)',
                '''forall (n : Nat), Le k n -> forall (a len : Nat), Le (r four) a -> Lt zero len ->
    Le (add a len) (add (r four) (r three)) -> forall (root : GxPublic Nat),
    QmVerdict l s probe c n (w four) (ryWrite r) a len root'''),
            'QjResult': (
                '(hkBase : SpMap -> Nat) '
                '(drTake drTop : Nat -> Nat) '
                '(HqBad : SpMap -> Nat -> SpMap -> SpMap -> SpMap -> Prop) '
                '(hkABI : SpMap -> Nat -> SpMap -> SpMap -> SpMap -> Bit) '
                '(QjAnswer : SiImage -> SpStep -> GvProbe -> SpConfig -> (SpConfig -> Prop) -> SpMap -> Nat -> Nat -> Nat -> NList -> SpMap -> SpMap -> Prop)',
                '''let z := hkBase r;
  Or (HqBad ip j r m w) (And (Holds (hkABI ip j r m w))
    (QjAnswer l s probe c E ip (drTake z) (drTop z) j tail r w))'''),
            'QjCalls': (
                '(siIp : Nat -> SiImage -> SpMap) (gePC : Nat) '
                '(ddStream : DdFetch -> Nat -> SxPermit -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpStep) '
                '(vsProbe : DdFetch -> Nat -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> GvProbe) '
                '(wzIn : Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
                '(HqEdge : DdFetch -> SiImage -> LrActions -> GxDevice -> GxInterrupt -> SpConfig -> Nat -> SpConfig -> SpConfig -> Prop) '
                '(GdLoaded : Nat -> SiImage -> SpConfig -> Prop) '
                '(qzZone : Nat -> Bit) '
                '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
                '(HqFault : SiImage -> DdFetch -> GxDevice -> (SpConfig -> Bit) -> GxInterrupt -> SpConfig -> Nat -> Prop) '
                '(QjResult : SiImage -> SpStep -> GvProbe -> SpConfig -> (SpConfig -> Prop) -> SpMap -> Nat -> NList -> SpMap -> SpMap -> SpMap -> Prop)',
                '''let ip := siIp gePC l;
  let s := ddStream d gePC gvAll dev guOff send;
  let probe := vsProbe d gePC dev guOff send;
  forall (n j : Nat) (tail : NList) (r m w : SpMap),
    let c := wzIn j tail r m w;
    let E := HqEdge d l plan dev send boot n c;
    Same (qzZone j) no -> Eq SpConfig (gvAfter s boot n) c -> Or (HqFault l d dev guOff send boot n)
      (And (GdLoaded gePC l c) (QjResult l s probe c E ip j tail r m w))'''),
        }
        for module, proof, owner, changes in (
            ('JettyProof', 'qjAnswer', 'QjAnswer', (
                ('finish zero', 'finish one'),
                ('Lt zero n', 'Eq Nat n zero'),
                ('r three', 'r four'),
                ('TrSpan page a n', 'TrSpan page n a'),
            )),
            ('JettyEnd', 'qjEnd', 'QjEnd', (
                ('post k', 'post zero'), ('v eight', 'v seven'),
            )),
            ('JettyFirst', 'qjUnique', 'theorem qjUnique', (
                ('qzLimit s c f e t k b (jtOut s c f t y) a',
                 'qzLimit s c e f k t a (jtOut s c e k x) b'),
                ('Eq SpConfig z f', 'Eq SpConfig z c'),
            )),
            ('JettyLater', 'qjLater', 'QjLater', (
                ('Le k n', 'Le n k'), ('Lt zero len', 'Le zero len'),
                ('add a len', 'add a a'), ('w four', 'w three'),
            )),
            ('JettyBox', 'jjLeaf', 'jjAt', (('succ (val p)', 'val p'),)),
            ('JettyMargins', 'jjLower', 'JjLower', (('nadd a d', 'nadd p d'),)),
            ('JettyMargins', 'jjUpper', 'JjUpper', (('n0 (n1 nz)', 'n1 nz'),)),
            ('JettyHoles', 'jjGap0', 'theorem jjGap0', (
                ('JjLower jjA', 'JjLower jjB'), ('JjUpper jjB', 'JjUpper jjC'),
            )),
            ('JettyCalls', 'qjCalls', 'QjResult', (('drTake z', 'drTop z'),)),
            ('JettyCalls', 'qjCalls', 'QjCalls', (('qzZone j', 'qzZone n'),)),
        ):
            with self.subTest(proof=proof, owner=owner):
                self.pair(module, proof, owner, *changes[0], factories.get(owner), changes[1:])

    def test_quartz_controls(self):
        # Check the production closure first. For expensive mismatches use
        # the same symbolic wiring check as Quay, with fixed expected terms.
        for module, proof, owner, factory, changes in (
            ('QuarryGap', 'qpSuffix', 'QpSuffix', None, (
                ('natSub n k', 'natSub k n'),
                ('s e gap', 's c gap'),
                ('s c n', 's c k'),
                ('add gap k', 'add gap n'),
            )),
            ('QuarryProof', 'qpVisit', 'QpUntil', (
                '(qzIn : SpConfig -> Bit) '
                '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) '
                '(QpSuffix : SpStep -> SpConfig -> SpConfig -> Nat -> Nat -> Prop)',
                '''forall (n : Nat), Same (qzIn (gvAfter s c n)) no ->
    And (Le k n) (And (Holds (qzIn e) -> Lt k n) (QpSuffix s c e k n))'''), (
                ('Le k n', 'Le n k'),
                ('Lt k n', 'Lt n k'),
                ('c e k n', 'c e n k'),
            )),
            ('QuillHead', 'qdHead', 'QdPath', None, (
                ('Eq Nat u q', 'Eq Nat u p'),
                ('QdNe v t', 'QdNe t v'),
                ('awAddr lit p a s', 'awAddr lit a p s'),
                ('y q', 'y a'),
            )),
            ('QuillLift', 'qdLift', 'QdPath', None, (
                ('pick Nat b r (lit 0x1)', 'pick Nat b (lit 0x1) r'),
                ('awFrame lit v', 'awFrame lit t'),
                ('natSub s', 'natSub r'),
                ('QdSelect f b', 'QdSelect f no'),
            )),
            ('QuillBytes', 'qdbRead', 'qdbFold', None, (
                ('n256 r', 'n256 v'),
            )),
            ('QuillProof', 'qdTable', 'QdTable', (
                '(QdPath : (W64 -> Nat) -> AvMem -> AvMem -> Nat -> Nat -> Nat -> QdNode) '
                '(gmRead : SpMap -> AvMem) '
                '(awFrame : (W64 -> Nat) -> Nat -> Nat)',
                '''QdPath alLit (gmRead m) (gmRead h) p u four (awFrame alLit root) (alLit 0x27) zero'''), (
                ('alLit root', 'alLit p'),
                ('gmRead h', 'gmRead m'),
            )),
            ('QuartzChange', 'qmChange', 'QmChange', (
                '(srLoad : SpMap -> Nat -> Nat -> Nat) '
                '(gaRam : SpConfig -> SpMap) '
                '(QmAt : SpStep -> SpConfig -> Nat -> Nat -> SpConfig -> SpMap -> Prop) '
                '(HkChanged : SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Prop) '
                '(beq : Nat -> Nat -> Bit)',
                '''let h := gaRam (gvAfter s c n);
  And (QdNe (srLoad m u eight) (srLoad h u eight))
    (forall (P : Prop), (forall (k : Nat) (e : SpConfig) (i : Nat), QmAt s c n k e m -> Lt i eight ->
      Same (beq (h (add u i)) (m (add u i))) no ->
      HkChanged s probe e (natSub n k) (add u i) -> P) -> P)'''), (
                ('srLoad m u', 'srLoad m n'),
                ('srLoad h u', 'srLoad m u'),
                ('Lt i eight', 'Lt i one'),
                ('h (add u i)', 'h (add u k)'),
                ('m (add u i)', 'm (add u k)'),
                ('natSub n k', 'natSub k n'),
                ('k) (add u i)', 'k) (add u k)'),
            )),
            ('QuartzBlocked', 'qmBlocked', 'QmBlocked', (
                '(srLoad : SpMap -> Nat -> Nat -> Nat) '
                '(gaRam : SpConfig -> SpMap) '
                '(QdTable : Nat -> SpMap -> SpMap -> Nat -> Nat -> Prop) '
                '(QmChange : SpStep -> GvProbe -> SpConfig -> Nat -> SpMap -> Nat -> Prop) '
                '(awNoCreate : Nat -> AvMem -> Nat -> Nat) '
                '(gmKeep : Nat -> Bit)',
                '''let h := gaRam (gvAfter s c n);
  let y := srLoad t a eight;
  let live := awNoCreate root (gmRead h) p;
  let table := forall (P : Prop), (forall (u : Nat), QdTable root m h p u -> QmChange s probe c n m u -> P) -> P;
  Or (And (QdNe a live) table) (And (Eq Nat a live)
    (Or (QmChange s probe c n t a) (And (Eq Nat y (srLoad h a eight))
      (Or (Lt y asPage) (Same (gmKeep y) no)))))'''), (
                ('root m h', 'root h m'),
                ('n m u', 'n t u'),
                ('n t a', 'n m a'),
            )),
            ('QuartzMiss', 'qmMiss', 'QmfBad', (
                '(AbBytes : Ao -> Bit -> Nat -> Nat -> Prop) '
                '(apGrant : Ao -> Bit -> Nat -> Bit) '
                '(aiBase : Nat -> Nat)',
                '''forall (i : Nat), Lt i n -> AbBytes o w a i -> Same (apGrant o w (aiBase (add a i))) no -> P'''), (
                ('AbBytes o w a i', 'AbBytes o w a n'),
                ('apGrant o w', 'apGrant o no'),
                ('add a i', 'add a n'),
            )),
            ('QuartzWidth', 'qmWidth', 'QmMiss', (
                '(gmPeek : LoView -> SpMap -> AvMem) (gaRam : SpConfig -> SpMap) '
                '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (aiBase : Nat -> Nat) '
                '(gmQuery : Nat -> AvMem -> Ao) '
                '(AbBytes : Ao -> Bit -> Nat -> Nat -> Prop) '
                '(apGrant : Ao -> Bit -> Nat -> Bit) '
                '(QmCause : SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Nat -> Bit -> Nat -> Prop)',
                '''let h := gaRam (gvAfter s c n);
  let q := gmQuery now (gmPeek guView h);
  forall (P : Prop), (forall (i : Nat), Lt i k -> AbBytes q w a i ->
    Same (apGrant q w (aiBase (add a i))) no -> QmCause s probe c n old now w (aiBase (add a i)) -> P) -> P'''), (
                ('gmQuery now', 'gmQuery old'),
                ('old now w', 'now old w'),
            )),
            ('QuartzProof', 'qmLife', 'QmLife', (
                '(QmPast : SpStep -> SpConfig -> Nat -> Prop) '
                '(QmVerdict : SiImage -> SpStep -> GvProbe -> SpConfig -> Nat -> Nat -> Bit -> Nat -> Nat -> GxPublic Nat -> Prop)',
                '''forall (n : Nat), QmPast s c n -> forall (b len : Nat),
  Le a b -> Lt zero len -> Le (add b len) (add a k) -> forall (root : GxPublic Nat),
  QmVerdict l s probe c n old w b len root'''), (
                ('w b len', 'w a len'),
                ('w b len', 'w b k'),
                ('c n old', 'c k old'),
                ('add a k', 'add b k'),
            )),
        ):
            for old, new in changes:
                with self.subTest(owner=owner, old=old, new=new):
                    self.pair(module, proof, owner, old, new, factory)

    def test_quay_controls(self):
        # Keep the production proof as the slice root. Lift costly dependencies
        # out of the actual declaration, then apply the factory back to those
        # same dependencies. The real proof still checks that specialization.
        # Test the wiring with symbolic operations, not unary image reduction.
        for module, proof, owner, params, expected, changes in (
            ('QuayTick', 'qzIdle', 'qzWatch', '(qzIn : SpConfig -> Bit)',
             'fun (c : SpConfig) => pick SpTick (qzIn c) (s c) spIdle', (
                 ('(s c) spIdle', 'spIdle (s c)'), ('spIdle', '(s c)'), ('(s c)', 'spIdle'))),
            ('QuayTick', 'qzTick', 'qzMask', '(qzWatch : SpStep -> SpStep)',
             'pick SpStep cut (qzWatch s) s', (
                 ('(qzWatch s) s', 's (qzWatch s)'), ('cut (qzWatch', 'no (qzWatch'))),
            ('QuayProof', 'qzStops', 'QzStops',
             '(vsScan : SpStep -> (SpConfig -> Bit) -> Nat -> SpConfig -> Nat) '
             '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (qzIn : SpConfig -> Bit) '
             '(qzWatch : SpStep -> SpStep) (VsLeast : SpStep -> (SpConfig -> Bit) -> SpConfig -> Nat -> Nat -> Prop)',
             'let j := vsScan s qzIn n c; And (VsLeast s qzIn c n j) '
             '(Eq SpConfig (gvAfter (qzWatch s) c n) (gvAfter s c j))', (
                 ('qzIn n c;', 'qzIn zero c;'), ('c n j', 'c j n'),
                 ('(qzWatch s) c n', '(qzWatch s) c j'), ('gvAfter s c j', 'gvAfter s c n'))),
            ('QuayOrder', 'qzuClosed', 'QzPass',
             '(gvAfter : SpStep -> SpConfig -> Nat -> SpConfig) (qzIn : SpConfig -> Bit) '
             '(GvClear : SpStep -> (SpConfig -> Bit) -> SpConfig -> Nat -> Prop)',
             'And (Eq SpConfig (gvAfter s c n) e) (GvClear s qzIn c n)', (
                 ('c n) e', 'c n) c'), ('qzIn c n', 'qzIn e n'), ('qzIn c n', 'qzIn c (succ n)'))),
            ('QuayMemory', 'qzMemory', 'FbMemory',
             '(RyRam : SpMap -> Prop) (gaRam : SpConfig -> SpMap) (RzRun : SpStep -> SpConfig -> SpConfig -> Prop)',
             'forall (c d : SpConfig), RyRam (gaRam c) -> RzRun s c d -> RyRam (gaRam d)', (
                 ('gaRam d', 'gaRam c'), ('s c d', 's d c'))),
            ('QuayOrdinary', 'qzLaw', 'qzRun', '(qzMask : SpStep -> Bit -> SpStep) (rzRun : SiImage -> SxPermit -> GxDevice -> GxInterrupt -> SpStep)',
             'qzMask (rzRun l p dev send) cut', (('send) cut', 'send) no'),)),
            ('QuayRaw', 'qzIssue', 'qzRun', '(qzMask : SpStep -> Bit -> SpStep) (rzRun : SiImage -> SxPermit -> GxDevice -> GxInterrupt -> SpStep)',
             'qzMask (rzRun l p dev send) cut', (('send) cut', 'send) yes'),)),
            ('QuayOrdinary', 'qzLaw', 'EoLaw',
             '(eoExec : SxPermit -> SpMap -> Nat -> SoOp -> Nat -> Nat -> NList -> SpMap -> SpMap -> SpMap -> SpConfig) '
             '(RzRun : SpStep -> SpConfig -> SpConfig -> Prop)',
             'forall (stack : NList) (r m w : SpMap), RzRun s (eoCfg pc stack r m w) '
             '(eoExec p ip pc o x k stack r m w)', (('o x k stack', 'o k x stack'),)),
            ('QuayRaw', 'qzIssue', 'frStep',
             '(gxUse : SxPermit -> SpConfig -> SpMap -> SpMap -> SpMap -> MeTag -> GxOp -> SpResult) '
             '(eoPost : Nat -> NList -> MeTag -> SpResult -> SpConfig)',
             'eoPost pc l t (gxUse p (eoCfg pc l r m w) r m w t op)', (('r m w t op', 'r w m t op'),)),
            ('QuayBlocks', 'qaFirst', 'QaBlock', '(QzHere : Nat -> Prop)',
             'forall (i : Nat), Le i k -> QzHere (add pc i)', (
                 ('Le i k', 'Le k i'), ('add pc i', 'add pc k'))),
            ('QuayBlocks', 'qaFirst', 'qzZone', '(alLit : W64 -> Nat) (qzBetween : Nat -> Nat -> Nat -> Bit) '
             '(leb : Nat -> Nat -> Bit) (orB : Bit -> Bit -> Bit)',
             'orB (leb pc (alLit 0x34d)) (orB (qzBetween (alLit 0x3dd) (alLit 0x3e0) pc) '
             '(orB (qzBetween (alLit 0x15f6) (alLit 0x1f9b) pc) (qzBetween (alLit 0x18e69) (alLit 0x19077) pc)))',
             [(hex(edge), hex(edge + delta)) for edge, delta in (
                 (0x34d, -1), (0x3dd, 1), (0x3e0, -1), (0x15f6, 1), (0x1f9b, -1), (0x18e69, 1), (0x19077, -1))] + [
                 ('0x15f6', '0x15c9'), ('0x1f9b', '0x1f6e'), ('0x18e69', '0x18d4e'), ('0x19077', '0x18f5c'),
                 ('0x18e69', '0x18d7b'), ('0x19077', '0x18f89'),
                 ('0x18e69', '0x18d98'), ('0x19077', '0x18fa6')]),
        ):
            for old, new in changes:
                with self.subTest(proof=proof, owner=owner, site=old):
                    self.pair(module, proof, owner, old, new, (params, expected))
        for old, new in (('leb lo pc', 'leb pc lo'), ('leb pc hi', 'leb hi pc')):
            with self.subTest(site=old):
                self.pair('QuayBlocks', 'qaSpan', 'qzBetween', old, new)

    def quay_factory(self, owner, line, params, expected):
        head, body = line.split(':=', 1)
        binders, result = head[len('def ' + owner):].rsplit(' : ', 1)
        args = ' '.join(re.findall(r'\(([\w ]+) :', params)).strip()
        inputs = ' '.join(re.findall(r'\(([\w ]+) :', binders)).strip()
        call = f'yqBody {args} {inputs}'
        if result.strip() == 'Prop':
            witness = f'(yqArg : {call}) : ({expected}) := yqArg'
        else:
            witness = f': Eq {result} ({call}) ({expected}) := fun (P : {result} -> Prop) (h : P ({call})) => h'
        return (f'def yqBody {params}{binders} : {result}:={body}\n'
                f'{head}:= {call}\n\ntheorem yqWire {params}{binders} {witness}\n\n')

    def test_barge_controls(self):
        # Keep every operation symbolic. Comparing concrete RAM branches on a
        # mismatch would exhaust fuel before reaching the changed continuation.
        (self.work / 'YrControls.form').write_text('''import BargeSource
import BightBase

theorem yrReal (h t d f v : Nat) (e : BuReal h t d f v) (P : Prop)
    (bad : Eq Nat v zero -> P) (low : Eq Nat v one -> P)
    (ok : Eq Nat v d -> Le t d -> Le d buCap -> Eq Nat (bpLink h t f) one -> P) : P := e P bad low ok

theorem yrRamPage (lit : W64 -> Av) (ret : Av -> Av)
    (eq lt : Av -> Av -> Av -> Av -> Av)
    (plus sat wrap mul band bor bxor shl shr : Av -> Av -> Av)
    (quot rem read8 read16 read32 read64 : Av -> Av -> (Av -> Av) -> Av)
    (write8 write16 write32 store : Av -> Av -> Av -> Av -> Av)
    (page cursor : Av) :
  Eq Nat (avN (P_pgRamPage Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr quot rem read8 read16 read32 read64 write8 write16 write32 store page cursor)) (avN (
  let z := lit 0x0;
  let one := lit 0x1;
  let bad := ret z;
  lt page (lit 0xffff800400000000) bad
    (eq (band page (lit 0xfff)) z
      (lt page (plus cursor (lit 0xffff800000000000)) (ret one) bad) bad))) :=
  eq_refl (avN (P_pgRamPage Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr quot rem read8 read16 read32 read64 write8 write16 write32 store page cursor))

theorem yrRamCheck (lit : W64 -> Av) (ret : Av -> Av)
    (eq lt : Av -> Av -> Av -> Av -> Av)
    (plus sat wrap mul band bor bxor shl shr : Av -> Av -> Av)
    (quot rem read8 read16 read32 read64 : Av -> Av -> (Av -> Av) -> Av)
    (write8 write16 write32 store : Av -> Av -> Av -> Av -> Av)
    (link : Av -> Av -> Av -> (Av -> Av) -> Av) (pool : Av) :
  Eq Nat (avN (P_pgRamCheck Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr quot rem read8 read16 read32 read64 write8 write16 write32 store link pool)) (avN (
  let z := lit 0x0;
  let one := lit 0x1;
  let bad := ret z;
  let base := lit 0x400000000;
  read64 pool (lit 0x8) (fun (head : Av) =>
    read64 pool (lit 0x10) (fun (cursor : Av) =>
      read64 pool (lit 0x18) (fun (limit : Av) =>
        read64 pool (lit 0x20) (fun (free : Av) =>
          let disabled := eq head z (eq cursor z (eq free z (ret one) bad) bad) bad;
          let accept := link head cursor free (fun (ok : Av) => eq ok one (ret limit) bad);
          let count := lt (sat cursor base) free bad accept;
          let aligned := eq (band (bor cursor free) (lit 0xfff)) z count bad;
          let bounds := lt cursor base bad (lt limit cursor bad aligned);
          let grant := eq (band limit (lit 0xfffff)) z bounds bad;
          eq limit z disabled (lt base limit (lt (lit 0xf40000000) limit bad grant) bad))))))) :=
  eq_refl (avN (P_pgRamCheck Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr quot rem read8 read16 read32 read64 write8 write16 write32 store link pool))

theorem yrTakeUser (lit : W64 -> Av) (ret : Av -> Av)
    (eq lt : Av -> Av -> Av -> Av -> Av)
    (plus sat wrap mul band bor bxor shl shr : Av -> Av -> Av)
    (quot rem read8 read16 read32 read64 : Av -> Av -> (Av -> Av) -> Av)
    (write8 write16 write32 store : Av -> Av -> Av -> Av -> Av)
    (zero : Av -> Av -> (Av -> Av) -> Av) (check : Av -> (Av -> Av) -> Av)
    (link : Av -> Av -> Av -> (Av -> Av) -> Av) (take : (Av -> Av) -> Av) (pool : Av) :
  Eq Nat (avN (P_pgTakeUser Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr quot rem read8 read16 read32 read64 write8 write16 write32 store zero check link take pool)) (avN (
  let z := lit 0x0;
  let one := lit 0x1;
  let bad := ret z;
  let size := lit 0x1000;
  let low := take ret;
  let clear := fun (frame : Av) => zero frame size (fun (ignored : Av) => ret frame);
  check pool (fun (limit : Av) => eq limit z bad (eq limit one low
    (read64 pool (lit 0x10) (fun (cursor : Av) =>
      let fresh := eq cursor limit low
        (store pool (lit 0x10) (plus cursor size) (clear (plus cursor (lit 0xffff800000000000))));
      read64 pool (lit 0x8) (fun (frame : Av) => eq frame z fresh
        (read64 frame z (fun (next : Av) => eq next frame bad
          (read64 pool (lit 0x20) (fun (free : Av) =>
            let rest := sat free size;
            link next cursor rest (fun (ok : Av) => eq ok one
              (store pool (lit 0x8) next (store pool (lit 0x20) rest (clear frame))) bad)))))))))))) :=
  eq_refl (avN (P_pgTakeUser Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr quot rem read8 read16 read32 read64 write8 write16 write32 store zero check link take pool))
''')
        for proof, owner, old, new in (
            ('yrReal', 'BuReal', 'v zero', 'v one'),
            ('yrReal', 'BuReal', 'v one', 'v zero'),
            ('yrRamPage', 'P_pgRamPage', 'lt page (lit', 'lt cursor (lit'),
            ('yrRamPage', 'P_pgRamPage', 'lt page (plus', 'lt cursor (plus'),
            ('yrRamPage', 'P_pgRamPage', 'plus cursor', 'plus page'),
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('YrControls', proof, owner, old, new)
        for old, new in (
            ('0x8)', '0x10)'), ('0x10)', '0x18)'), ('0x18)', '0x20)'), ('0x20)', '0x8)'),
            ('eq limit z', 'eq cursor z'), ('ret limit', 'ret cursor'),
            ('sat cursor base', 'sat limit base'), ('lt limit cursor', 'lt cursor limit'),
            ('link head cursor free', 'link head cursor head'),
        ):
            with self.subTest(check=old):
                self.pair('YrControls', 'yrRamCheck', 'P_pgRamCheck', old, new)
        for old, new in (
            ('eq limit z bad', 'eq limit z low'), ('eq limit one low', 'eq limit one bad'),
            ('eq cursor limit', 'eq cursor z'), ('eq next frame', 'eq next z'),
            ('link next cursor rest', 'link next cursor free'),
            ('0x8) next', '0x8) frame'), ('0x20) rest', '0x20) free'),
            ('store pool (lit 0x8)', 'store pool (lit 0x10)'),
            ('store pool (lit 0x20)', 'store pool (lit 0x18)'),
            ('clear frame', 'clear next'),
        ):
            with self.subTest(take=old):
                self.pair('YrControls', 'yrTakeUser', 'P_pgTakeUser', old, new)

    def test_bay_controls(self):
        (self.work / 'YbControls.form').write_text('''import BayBase

theorem ybReject (s : SpStep) (c : SpConfig) (origin : Nat) (h : BhBad s c origin)
    (P : Prop) (k : forall (l : NList) (r m w : SpMap),
      RzRun s c (eoCfg (add origin ib54) l r m w) -> P) : P := h P k
theorem ybOff (h t f : Nat) : Eq Nat (bcOff h t f) (pick Nat (phNe h zero) zero
  (pick Nat (phNe t zero) zero (pick Nat (phNe f zero) zero one))) := refl Nat (bcOff h t f)
''')
        for proof, owner, old, new in (
            ('ybReject', 'BhBad', 'ib54', 'ib05'),
            ('ybOff', 'bcOff', 'phNe f', 'phNe t'),
            ('ybOff', 'bcOff', 'phNe t', 'phNe h'),
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('YbControls', proof, owner, old, new)

    def test_installed_text_pre_burst_gap(self):
        # Keep the previous EFI, root and CPU text padding as stale controls.
        (self.work / 'ElfPayload.form').touch()
        # Check the other end of that page as well. The former distance
        # to the user floor is one page too long for this linked image.
        for distance in ('0x282000', '0x283000'):
            with self.subTest(distance=distance):
                self.pair('OvenPage', 'oxPage', 'theorem owFetch',
                          '(alBits 0x281000)', f'(alBits {distance})', reject='owFetch')
        for old in ('0x976', '0x7ed', '0x92d', '0x7a4', '0x71c', '0x4e2', '0x462'):
            with self.subTest(old=old):
                self.pair('OvenReach', 'oxReach', 'theorem oxReach',
                          '(alBits 0x26)', f'(alBits {old})')

    def test_brook_seam(self):
        # A lookup beginning on the next slab must resolve to the immediate
        # successor, not the site after it, even when the byte PC is right.
        (self.work / 'SeamTarget.form').write_text('''import PathSeam

def seamNext (k : Nat) : Nat := succ k

theorem seamTarget (i : SeImage) (s t : SeSite) (x : SeImage) (k a b : Nat)
    (h : PhWindow i (sePush s seEnd) k a) (next : PhWindow i (sePush t x) (succ k) b)
    (e : Eq Nat (siCount a (seBytes s)) b) (u : Lt zero (siLength (seBytes s))) :
    PhJump i (seamNext k) b :=
  @eq_trans Nat (seLookup gePC i b) (succ k) (seamNext k)
    (pjSeam i s t x k a b h next e u) (refl Nat (succ k))
''')
        self.pair('SeamTarget', 'seamTarget', 'seamNext', 'succ k', 'succ (succ k)')

    def test_brook_edges(self):
        # Observe the displacement byte directly, not by normalizing a linked image.
        # For the two calls back to low text, record the second displacement
        # byte and the stale low pairs alongside the single-byte controls.
        calls = {102480: ('ib5a', (('ib62', 'ib5e'), ('iba1', 'ib5f'))),
                 102484: ('ibb9', (('ib29', 'ibbd'),))}
        for slab, prefix, sites in (
            ('Page', 'xr', [(102175, '4d'), (102183, '2b'), (102191, '09')]),
            ('Link', 'xl', [(102207, '17'), (102210, '56'), (102218, '09')]),
            ('Check', 'xc', [(102244, '04'), (102248, '26'), (102252, '0f'), (102260, 'e9'),
                             (102264, 'd2'), (102268, 'c1'), (102280, '8c'), (102290, '64'),
                             (102294, '69'), (102299, '3f')]),
            # Check call, reject PC, fallback, cycle, link call and bad link.
            ('Take', 'xh', [(102411, '19'), (102416, '20'), (102420, 'fd'), (102430, '7f'),
                            (102437, 'c8'), (102450, '17'), (102455, '7f')]),
            # Commit, exhausted cursor, zero and low allocator calls.
            ('Tail', 'xt', [(102462, '40'), (102466, '49'), (102480, '74'), (102484, '3b')]),
        ):
            for site, byte in sites:
                with self.subTest(site=site):
                    owner = f'{prefix}Op{site}'
                    proof = f'ybEdge{site}'
                    value = f'(gfTail (seBytes {owner}))'
                    if site in (102244, 102248, 102252, 102260, 102264, 102268, 102280,
                                102416, 102420, 102437):  # two-byte near Jcc opcode
                        value = f'(gfTail {value})'
                    prior = f'eq_refl ib{byte}'
                    mutations = [('ib' + byte, 'ib02')]
                    if site in calls:
                        high, stale = calls[site]
                        # Retain mutation-only constants in the positive slice.
                        saved = 'nil'
                        for lo, hi in stale:
                            saved = f'(cons {lo} (cons {hi} {saved}))'
                        prior = f'(fun (old : NList) => {prior}) {saved}'
                        encoded = (f'se_C ib30 ib{byte} {high} ibf9 ibff so_C me_c '
                                   '(refl SoOp so_C) (refl MeTag me_c)')
                        mutations = [(encoded, f'seRaw me_c (cons ibe8 (cons {lo} (cons {hi} '
                                               '(cons ibf9 (cons ibff nil)))))')
                                     for lo, hi in (('ib02', high), *stale)]
                    (self.work / 'YbEdge.form').write_text(
                        f'import Brook{slab}Text\nimport GlobalFetch\n\n'
                        f'theorem {proof} : Eq Nat (gfHead {value}) ib{byte} := {prior}\n')
                    self.pair('YbEdge', proof, owner, *mutations[0], more=mutations[1:])

    def test_brook_fields(self):
        for slab, prefix, site, old, new in (
            ('Check', 'xc', 102230, 'ib08', 'ib10'),  # head
            ('Check', 'xc', 102233, 'ib10', 'ib08'),  # cursor
            ('Check', 'xc', 102236, 'ib18', 'ib10'),  # limit
            ('Check', 'xc', 102239, 'ib20', 'ib18'),  # free
            ('Take', 'xh', 102405, 'ib30', 'ib20'),  # frame
            ('Take', 'xh', 102458, 'ib08', 'ib10'),  # publish next
            ('Tail', 'xt', 102461, 'ib20', 'ib18'),  # debit free
            ('Tail', 'xt', 102477, 'ib10', 'ib08'),  # advance cursor
        ):
            with self.subTest(site=site):
                self.pair('Brook' + slab + 'Sites', f'{prefix}Field{site}',
                          f'{prefix}Op{site}', old, new)

    def test_wave_controls(self):
        # Keep expectations fixed while pair() changes one sliced body at a time.
        (self.work / 'XwControls.form').write_text('''import SpringMatch
import WashArenaText
import GlobalFetch
import WaveBase

theorem xwGuard (p : SxPermit) (a n : Nat) (h : SzOpen p a n) (c : SpConfig) :
    Holds (gxCan p c yes a n) := h c
theorem xwCount (r : SpMap) : Eq SpMap (szCopy r) (upd r one (r two)) := refl SpMap (szCopy r)
theorem xwRep (r w : SpMap) : Eq GxOp (szOp r w) (gxOp zero (r four) (r one)
    (fun (unused : Nat) => gxReply (szDone r) w zero zero no no no)) := refl GxOp (szOp r w)
theorem xwClear (ip : SpMap) (pc : Nat) (r m : SpMap) (a n : Nat) :
    Eq SpMap (zoMem ip pc r m a n) (srStore (eoPushIp r m ip pc) a n zero) :=
  refl SpMap (zoMem ip pc r m a n)
theorem xwPush (ip : SpMap) (pc : Nat) (r m : SpMap) :
    Eq SpMap (eoPushIp r m ip pc) (srStore m (eoBase r) eight (ip (succ pc))) :=
  refl SpMap (eoPushIp r m ip pc)
theorem xwPair (r : SpMap) (a n : Nat) : Eq SpMap (wqPair r a n) (upd (upd r four a) three n) :=
  refl SpMap (wqPair r a n)
def xwEmpty : SpMap := fun (i : Nat) => zero
theorem xwLink : Eq Nat (wsLink xwEmpty) zero := eq_refl zero
theorem xwFail : Eq Bit (wsFail xwEmpty) yes := eq_refl yes
theorem xwTake : Eq Nat (wsTake xwEmpty) zero := eq_refl zero
theorem xwReady : Eq Bit (wsReady xwEmpty) yes := eq_refl yes
theorem xwWitness : xrOut xwEmpty yes yes :=
  @and_intro (Eq Bit yes yes) (Eq Nat zero zero) (eq_refl yes) (eq_refl zero)
theorem xwRip : Eq Nat (gfHead (gfTail (gfTail (gfTail (seBytes zaOp796))))) ib41 := eq_refl ib41
theorem xwRipHigh : Eq Nat (gfHead (gfTail (gfTail (gfTail (gfTail (seBytes zaOp796)))))) ibb4 :=
  (fun (prior : Nat) => eq_refl ibb4) iba4
theorem xwRefill (s : SpStep) (ip : SpMap) (d : Nat) (w : SpMap) (c : SpConfig)
    (h : WvBad s ip d w c) (Q : Prop)
    (k : forall (y e : Nat) (l : NList) (r m : SpMap), DfAllowed y e -> DmMode e ->
      FjIn ip d ib30 (add raFill ib20) r m -> RyRam m ->
      RzRun s c (eoCfg rdTake (cons (add raFill ib20) l) r m w) -> Eq Bit (bhSound m) no -> Q) : Q := h Q k
theorem xwMode (e : Nat) (h : DmMode e) (P : Prop) (r : Eq Nat e four -> P) (w : Eq Nat e six -> P) : P := h P r w
theorem xwAuth (y e : Nat) (h : DfAllowed y e) : And (Lt y asPage)
    (And (Eq Nat (dfTag y) four) (Eq Bit (beq (dfCheck y e) zero) no)) := h
theorem xwReturn (ip : SpMap) (j : Nat) (l : NList) (r w : SpMap) :
    Eq GxOp (szReturn ip (cons j l) r w) (frRet ip j r w) := refl GxOp (frRet ip j r w)

# Abstract continuations keep reads, writes, clears and returns distinguishable.
theorem xwkZero (lit : W64 -> Av) (ret : Av -> Av)
    (eq lt : Av -> Av -> Av -> Av -> Av)
    (plus sat wrap mul band bor bxor shl shr : Av -> Av -> Av)
    (quot rem read8 read16 read32 read64 : Av -> Av -> (Av -> Av) -> Av)
    (write8 write16 write32 write64 : Av -> Av -> Av -> Av -> Av)
    (fill : Av -> Av -> Av -> (Av -> Av) -> Av) (dst bytes : Av) :
    Eq Nat (avN (P_kZero Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr
      quot rem read8 read16 read32 read64 write8 write16 write32 write64 fill dst bytes))
    (avN (let z := lit 0x0;
  fill dst z bytes (fun (ignored : Av) => ret z))) :=
  eq_refl (avN (P_kZero Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr
      quot rem read8 read16 read32 read64 write8 write16 write32 write64 fill dst bytes))

theorem xwpgTake (lit : W64 -> Av) (ret : Av -> Av)
    (eq lt : Av -> Av -> Av -> Av -> Av)
    (plus sat wrap mul band bor bxor shl shr : Av -> Av -> Av)
    (quot rem read8 read16 read32 read64 : Av -> Av -> (Av -> Av) -> Av)
    (write8 write16 write32 write64 : Av -> Av -> Av -> Av -> Av)
    (alloc : Av -> (Av -> Av) -> Av) (zero : Av -> Av -> (Av -> Av) -> Av) (pgPool : Av) :
    Eq Nat (avN (P_pgTake Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr
      quot rem read8 read16 read32 read64 write8 write16 write32 write64 alloc zero pgPool))
    (avN (read64 pgPool (lit 0x0) (fun (frame : Av) =>
    eq frame (lit 0x0)
      (alloc (lit 0x1000) (fun (fresh : Av) => ret fresh))
      (read64 frame (lit 0x0) (fun (link : Av) =>
        write64 pgPool (lit 0x0) link
          (zero frame (lit 0x1000) (fun (ignored : Av) => ret frame))))))) :=
  eq_refl (avN (P_pgTake Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr
      quot rem read8 read16 read32 read64 write8 write16 write32 write64 alloc zero pgPool))

theorem xwkAlloc (lit : W64 -> Av) (ret : Av -> Av)
    (eq lt : Av -> Av -> Av -> Av -> Av)
    (plus sat wrap mul band bor bxor shl shr : Av -> Av -> Av)
    (quot rem read8 read16 read32 read64 : Av -> Av -> (Av -> Av) -> Av)
    (write8 write16 write32 write64 : Av -> Av -> Av -> Av -> Av)
    (clear : Av -> Av -> (Av -> Av) -> Av) (arenaBase requested : Av) :
    Eq Nat (avN (P_kAlloc Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr
      quot rem read8 read16 read32 read64 write8 write16 write32 write64 clear arenaBase requested))
    (avN (let z := lit 0x0;
  let fail := ret z;
  let rounded := band (plus requested (lit 0xfff)) (lit 0xfffffffffffff000);
  eq requested z fail
    (read64 arenaBase z (fun (cursor : Av) =>
      read64 arenaBase (lit 0x8) (fun (limit : Av) =>
        let room := sat limit cursor;
        let ptr := plus cursor (lit 0xffff800000000000);
        lt room requested fail (lt room rounded fail
          (write64 arenaBase z (plus cursor rounded)
            (clear ptr rounded (fun (cleared : Av) => ret ptr))))))))) :=
  eq_refl (avN (P_kAlloc Av Av lit ret eq lt plus sat wrap mul band bor bxor shl shr
      quot rem read8 read16 read32 read64 write8 write16 write32 write64 clear arenaBase requested))
''')
        for module, proof, owner, old, new in (
            # The raw LEA changes just byte 3 of the observed encoding.
            ('XwControls', 'xwRip', 'zaOp796',
             'se_P ib30 ib41 ibb4 ib0c ib00 so_P me_e (refl SoOp so_P) (refl MeTag me_e)',
             'seRaw me_e (cons ib48 (cons ib8d (cons ib05 (cons ib42 (cons ibb4 (cons ib0c (cons ib00 nil)))))))'),

            ('XwControls', 'xwRipHigh', 'zaOp796',
             'se_P ib30 ib41 ibb4 ib0c ib00 so_P me_e (refl SoOp so_P) (refl MeTag me_e)',
             'seRaw me_e (cons ib48 (cons ib8d (cons ib05 (cons ib41 (cons iba4 (cons ib0c (cons ib00 nil)))))))'),
            ('XwControls', 'xwGuard', 'SzOpen', 'yes a n', 'yes a a'),
            ('XwControls', 'xwCount', 'szCopy', 'r two', 'r one'),
            ('XwControls', 'xwRep', 'szOp', 'r one', 'r two'),
            ('XwControls', 'xwReturn', 'szReturn', 'ip j', 'ip zero'),
            ('XwControls', 'xwClear', 'zoMem', 'n zero', 'n one'),
            ('XwControls', 'xwClear', 'zoMem', 'a n zero', 'a a zero'),
            ('XwControls', 'xwPush', 'eoPushIp', '(succ pc)', 'pc'),
            ('XwControls', 'xwPush', 'eoPushIp', 'eight', 'four'),
            ('XwControls', 'xwPair', 'wqPair', 'three n', 'three a'),
            ('XwControls', 'xwLink', 'wsLink', 'srLoad m (wsHead m) eight', 'one'),
            ('XwControls', 'xwFail', 'wsFail', 'phGt asPage (wsRoom m)', 'no'),
            ('XwControls', 'xwTake', 'wsTake', 'pick Nat (wsEmpty m) (wsValue m) (wsHead m)', 'one'),
            ('XwControls', 'xwReady', 'wsReady', 'pick Bit (wsFail m) yes (wqGood (wsAddr m))', 'no'),
            ('XwControls', 'xwRefill', 'WvBad',
             '''let back := add raFill ib20;
  forall (Q : Prop), (forall (y e : Nat) (l : NList) (r m : SpMap), DfAllowed y e -> DmMode e ->
    FjIn ip d ib30 back r m -> RyRam m -> RzRun s c (eoCfg rdTake (cons back l) r m w) ->
    Eq Bit (bhSound m) no -> Q) -> Q''', 'forall (Q : Prop), Q'),
            ('XwControls', 'xwMode', 'DmMode', 'e six', 'e four'),
            ('XwControls', 'xwAuth', 'DfAllowed', 'zero) no', 'zero) yes'),
            ('XwControls', 'xwWitness', 'xrOut', 'm)) zero)', 'm)) one)'),
            ('XwControls', 'xwpgTake', 'P_pgTake',
             'write64 pgPool (lit 0x0) link\n          (zero frame (lit 0x1000) (fun (ignored : V) => ret frame))',
             'zero frame (lit 0x1000) (fun (ignored : V) => write64 pgPool (lit 0x0) link (ret frame))'),
            ('XwControls', 'xwkAlloc', 'P_kAlloc',
             'write64 arenaBase z (plus cursor rounded)\n            (clear ptr rounded (fun (cleared : V) => ret ptr))',
             'clear ptr rounded (fun (cleared : V) => write64 arenaBase z (plus cursor rounded) (ret ptr))'),
            ('XwControls', 'xwkZero', 'P_kZero', 'fill dst z bytes', 'fill dst bytes bytes'),
            ('XwControls', 'xwpgTake', 'P_pgTake', 'read64 frame', 'read64 pgPool'),
            ('XwControls', 'xwpgTake', 'P_pgTake', '0x0) link', '0x0) frame'),
            ('XwControls', 'xwpgTake', 'P_pgTake', 'zero frame', 'zero link'),
            ('XwControls', 'xwkAlloc', 'P_kAlloc', 'eq requested z', 'eq requested requested'),
            ('XwControls', 'xwkAlloc', 'P_kAlloc', 'lt room requested', 'lt requested room'),
            ('XwControls', 'xwkAlloc', 'P_kAlloc', 'lt room rounded', 'lt room requested'),
            ('XwControls', 'xwkAlloc', 'P_kAlloc', '0xfffffffffffff000', '0xffffffffffffe000'),
            ('XwControls', 'xwkAlloc', 'P_kAlloc', 'plus cursor rounded', 'plus cursor requested'),
            ('XwControls', 'xwkAlloc', 'P_kAlloc', 'clear ptr rounded', 'clear ptr requested'),
        ):
            with self.subTest(owner=owner, site=old):
                self.pair(module, proof, owner, old, new)

    def test_draw_controls(self):
        # Fixed symbolic observations. Cut each theorem separately so that even
        # shared helpers are mutated only in the closure being exercised.
        (self.work / 'XdControls.form').write_text('''import DrawBase
import DeckMatch
import DutyInv

theorem xdMask (m k : Nat) : Eq Nat (afMask m k)
    (pick Nat (avTest k (alLit 0x40)) (swAnd (swRight m k) one) zero) :=
  refl Nat (afMask m k)

theorem xdGrant (x p : Nat) : Eq Nat (dmGrant x p)
    (let rights := swLeft p ib09;
     let upper := swRight p one;
     let execbit := swRight p two;
     let lower := swOr p upper;
     let any := swOr lower execbit;
     let present := swAnd one any;
     let writebit := swAnd two p;
     let notexec := swXor one execbit;
     let nxbit := swLeft notexec ib3f;
     let access := swOr present writebit;
     let flags := swOr access nxbit;
     let fields := swOr flags rights;
     let user := swOr four fields;
     swOr user x) := refl Nat (dmGrant x p)

theorem xdInputs (r : SpMap) : Eq Nat (dmPte r) (dmGrant (r four) (r three)) :=
  refl Nat (dmPte r)

theorem xdAllowed (y e : Nat) (h : DfAllowed y e) :
    And (Lt y asPage) (And (Eq Nat (swAnd y (alLit 0x1ff)) four)
      (Eq Bit (beq (afRights (afKey y) e) zero) no)) := h

theorem xdSub (x y : Nat) : Eq Nat (duSub x y) (pick Nat (leb y x) (swSub x y) zero) :=
  refl Nat (duSub x y)

theorem xdStore (m : SpMap) (a v : Nat) : Eq SpMap (srStore m a eight v)
    (fun (p : Nat) => pick Nat (beq p a) (srByte v) (srStore m (succ a) seven (srRest v) p)) :=
  refl SpMap (srStore m a eight v)

theorem xdFrame (ip : SpMap) (b k j old hi : Nat) (m v : SpMap) (h : DuFrame ip b k j old hi m v) :
    And (FjHome ip b k j old v) (DuKeep (fjTop b k) hi m v) := h

theorem xdPost (s : SpStep) (ip : SpMap) (d g : Nat) (w : SpMap) (c : SpConfig) (P : Prop)
    (h : DrPool s ip d g w c P) (y e : Nat) (l : NList) (r m : SpMap)
    (a : DfAllowed y e) (mode : DmMode e) (entry : FjIn ip d ib30 (add raFill ib20) r m)
    (ram : RyRam m) (run : RzRun s c (eoCfg rdTake (cons (add raFill ib20) l) r m w))
    (k : forall (f : Nat), Lt f swBase -> DuOut s d ib30 (add raFill ib20) (r eight) (drHi g) l w m
      (eoCfg rdTake (cons (add raFill ib20) l) r m w) f -> P) : P :=
  h y e l r m a mode entry ram run (fun (f : Nat) (fit : Lt f swBase) => k f fit)

theorem xdCall (ip : SpMap) (pc dst : Nat) (l : NList) (r m w : SpMap) :
    Eq SpConfig (dkInto ip pc dst l r m w)
      (eoCfg dst (cons (succ pc) l) (eoInvoke r) (eoPushIp r m ip pc) w) :=
  refl SpConfig (dkInto ip pc dst l r m w)
''')
        for module, proof, owner, old, new in (
            ('DeckMakeSites', 'rdmField5808', 'rdmOp5808', 'ib09', 'ib08'),
            ('DeckFillSites', 'rdfField6248', 'rdfOp6248', 'ibe8', 'ibe0'),
            ('DeckFillSites', 'rdfField6250', 'rdfOp6250', 'ibe8', 'ibe0'),
            ('DeckRight', 'dkRead', 'afRights', '0x3e', '0x3f'),
            ('DeckRight', 'dkWrite', 'afRights', '0xc', '0xd'),
            ('DeckRight', 'dkKey', 'afKey', '0x9', '0x8'),
            ('XdControls', 'xdMask', 'afMask', '0x40', '0x20'),
            ('XdControls', 'xdMask', 'afMask', 'swRight m key', 'swRight m m'),
            ('XdControls', 'xdGrant', 'dmGrant', 'swOr user x', 'swXor user x'),
            ('XdControls', 'xdGrant', 'dmGrant', 'swXor one', 'swOr one'),
            ('XdControls', 'xdGrant', 'dmGrant', 'ib09', 'ib08'),
            ('XdControls', 'xdGrant', 'dmGrant', 'ib3f', 'ib3e'),
            ('XdControls', 'xdInputs', 'dmPte', 'r four', 'r three'),
            ('XdControls', 'xdInputs', 'dmPte', 'r three', 'r four'),
            ('XdControls', 'xdAllowed', 'DfAllowed', 'zero) no', 'zero) yes'),
            ('XdControls', 'xdAllowed', 'dfCheck', 'afKey y', 'afKey e'),
            ('XdControls', 'xdSub', 'duSub', 'y) zero', 'y) one'),
            ('XdControls', 'xdStore', 'srStore', 'srByte v', 'v'),
            ('DraftReadback', 'dfOut', 'DfReturn', 'srLoad n a eight', 'srLoad n a four'),
            ('DockPort', 'djpBytes', 'djInv', 'ib3f', 'ib3e'),
            ('DutyPort', 'diDevice', 'diDev', 'frRet ip j', 'frRet ip zero'),
            ('XdControls', 'xdFrame', 'DuFrame', 'hi m v', 'hi m m'),
            ('DrawRequest', 'drRequest', 'DrPool', 'DfAllowed y e', 'DfAllowed e y'),
            ('XdControls', 'xdPost', 'DrPool',
             '(forall (f : Nat), Lt f swBase -> DuOut s d ib30 back (r eight) (drHi g) l w m '
             '(eoCfg rdTake (cons back l) r m w) f -> P) -> ', ''),
            ('XdControls', 'xdCall', 'dkInto', 'succ pc', 'succ dst'),
            ('XdControls', 'xdCall', 'dkInto', 'm ip pc', 'm ip dst'),
        ):
            with self.subTest(proof=proof, owner=owner, site=old):
                self.pair(module, proof, owner, old, new)

    def test_flight_fields(self):
        for site, old, new in (
            (6027, 'ibe8', 'ibe0'),  # root spill
            (6032, 'ib27', 'ib26'),  # initial shift
            (6041, 'ibe0', 'ib60'),  # shift count reload
            (6043, 'ibd8', 'ibd0'),  # shifted value store
            (6045, 'ibff', 'ibfe'),  # index mask
            (6049, 'ib08', 'ib04'),  # slot stride
            (6059, 'ibd0', 'ib60'),  # effective address store
            (6061, 'ib0c', 'ib0b'),  # leaf test
            (6066, 'ibc8', 'ibc0'),  # lookup result store
            (6095, 'ibf0', 'ib60'),  # create argument
            (6096, 'ib60 ib00', 'ib60 ib01'),  # create == 0
        ):
            with self.subTest(site=site):
                module, prefix = ('FlightTurnSites', 'ft') if site >= 6095 else ('FlightSites', 'fc')
                self.pair(module, f'{prefix}Field{site}', f'{prefix}Op{site}', old, new)

    def test_flight_bytes(self):
        for site, owner, encoding, old, new in (
            (6042, 'se_2', '48 d3 e8', 'ibe8', 'ibe0'),  # SHR -> SHL
            (6046, 'se_B', '48 21 c8', 'ib21', 'ib09'),  # AND -> OR
            (6065, 'se_qBase', '48 8b 00', 'ib48', 'ib40'),  # narrow read
            (6069, 'se_D', '48 39 c8', 'ib39', 'ib01'),  # zero comparison
        ):
            with self.subTest(site=site):
                expected = 'nil'
                for byte in reversed(encoding.split()):
                    expected = f'(cons ib{byte} {expected})'
                proof = f'xfBytes{site}'
                (self.work / 'XfBytes.form').write_text(
                    f'import FlightText\n\ntheorem {proof} :\n'
                    f'    Eq NList (seBytes fcOp{site}) {expected} :=\n'
                    f'  refl NList {expected}\n')
                self.pair('XfBytes', proof, owner, old, new)

    def test_flight_state(self):
        (self.work / 'XfState.form').write_text('''import FleetBook
import FlightRoot

theorem xfRoot : Eq NList (seBytes flRoot) frFirst := refl NList frFirst
theorem xfLast : Eq NList (seBytes flPrior) frLast := refl NList frLast
theorem xfRead (r w : SpMap) : Eq SpMap (frRead r w) (upd r zero (w four)) :=
  refl SpMap (frRead r w)
theorem xfPop (r : SpMap) : Eq SpMap (frPop r) (upd r seven (swAdd (r seven) eight)) :=
  refl SpMap (frPop r)
theorem xfRet (ip : SpMap) (j : Nat) (r w : SpMap) : Eq GxOp (frRet ip j r w)
    (gxOp (r seven) zero zero (fun (x : Nat) =>
      gxReply (frPop r) w zero x no (notB (beq (ip j) x)) no)) :=
  refl GxOp (frRet ip j r w)
theorem xfPush (r m ip : SpMap) (pc : Nat) : Eq SpMap (eoPushIp r m ip pc)
    (srStore m (eoBase r) eight (ip (succ pc))) := refl SpMap (eoPushIp r m ip pc)
theorem xfSeed (b : Nat) (m : SpMap) (i : Nat) : Eq Nat (fjSeed b m i)
    (srLoad m (add b (fjOff i)) eight) := refl Nat (fjSeed b m i)
theorem xfDev (ip : SpMap) (dev : GxDevice) (h : FrDevice ip dev) :
    And (forall (l : NList) (r w : SpMap), Eq GxOp (dev fcRoot l r w me_K frFirst) (rzMove (frRead r w) w))
      (forall (j : Nat) (l : NList) (r w : SpMap), Eq GxOp (dev (succ fcRoot) (cons j l) r w me_t frLast) (frRet ip j r w)) := h
theorem xfWord (u v : SpMap) : Eq SpMap (fsWord u v) (upd u ib05 (srLoad v (u ib06) eight)) :=
  refl SpMap (fsWord u v)
''')
        for proof, owner, old, new in (
            ('xfDev', 'FrDevice', 'me_K frFirst', 'me_t frFirst'),
            ('xfRoot', 'flRoot', 'ibd8', 'ibd0'),
            ('xfLast', 'flPrior', 'ibc3', 'ib90'),
            ('xfRead', 'frRead', 'w four', 'w three'),
            ('xfPop', 'frPop', 'eight', 'four'),
            ('xfRet', 'frRet', 'ip j', 'ip zero'),
            ('xfRet', 'frRet', 'r seven', 'r eight'),
            ('xfPush', 'eoPushIp', 'ip (succ pc)', 'ip pc'),
            ('xfSeed', 'fjSeed', 'add b', 'add zero'),
            ('xfWord', 'fsWord', 'u ib06', 'u ib05'),  # effective address register
            ('xfWord', 'fsWord', 'srLoad v', 'srLoad u'),
            ('xfWord', 'fsWord', 'eight', 'four'),
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('XfState', proof, owner, old, new)

    def test_trail_sites(self):
        for module, prefix, site, old, new in (
            ('Slot', 'sn', 7892, 'ib04', 'ib00'),  # initial mask
            ('Slot', 'sn', 7894, 'ibe0', 'ibd0'),  # mode
            ('Slot', 'sn', 7895, 'ib02', 'ib01'),
            ('Slot', 'sn', 7898, 'ib05', 'ib04'),
            ('Slot', 'sn', 7904, 'ib07', 'ib05'),
            ('Slot', 'sn', 7909, 'ibd0', 'ibc0'),  # cursor
            ('Rim', 'rn', 7914, 'ibd0', 'ibc0'),  # walk argument
            ('Refill', 'rf', 7953, 'ibd0', 'ibc8'),
            ('Refill', 'rf', 7954, 'ibc8', 'ib00'),
            ('Refill', 'rf', 7955, 'ibc0', 'ib00'),
            ('Refill', 'rf', 7956, 'ibb0', 'ib00'),
            ('Rights', 'ru', 7983, 'ibb8', 'ibb0'),  # required permissions
            ('Rights', 'ru', 7987, 'ib10', 'ib20'),  # page stride
        ):
            with self.subTest(site=site):
                self.pair(module + 'Sites', f'{prefix}Field{site}', f'{prefix}Op{site}', old, new)

    def test_trail_edges(self):
        # Pin the encoded displacements separately from the chart destinations.
        # The scan calls at sites 7916 and 7957 retain their relative targets.
        for module, owner, encoding, old, new in (
            ('RimText', 'rnOp7916', 'e8 50 df ff ff', 'ib50', 'ib00'),
            ('RimText', 'rnOp7916', 'e8 50 df ff ff', 'ib50', 'ib2d'),
            ('RefillText', 'rfOp7957', 'e8 84 e1 ff ff', 'ib84', 'ib00'),
            ('RefillText', 'rfOp7957', 'e8 84 e1 ff ff', 'ib84', 'ib61'),
            ('RightsText', 'ruOp7985', '0f 85 52 01 00 00', 'ib52', 'ib00'),
            ('RightsText', 'ruOp7990', 'e9 8f fe ff ff', 'ib8f', 'ib00'),
            # pgFill at 0x106987 targets pgTakeUser at 0x16ab1c. Reject
            # the prior links, older allocators and the low-only call.
            *(('DeckFillText', 'rdfOp6233', 'e8 90 41 06 00', 'ib90 ib41 ib06 ib00', stale)
              for stale in ('iba2 ib3d ib06 ib00', 'ib22 ib3d ib06 ib00',
                            'ib6e ib3b ib06 ib00', 'ib99 ib3b ib06 ib00',
                            'ibe5 ib39 ib06 ib00', 'ibcc ib1d ib06 ib00',
                            'ib95 ib37 ib06 ib00', 'ib91 ib1b ib06 ib00',
                            'ib7c ib1b ib06 ib00', 'ib15 ibfc ibff ibff')),
        ):
            with self.subTest(owner=owner, mutation=new):
                expected = 'nil'
                for byte in reversed(encoding.split()):
                    expected = f'(cons ib{byte} {expected})'
                # Keep mutation-only byte names in the transitive cut. The
                # equality itself still pins every byte to the original.
                mutation = 'nil'
                for byte in reversed(new.split()):
                    mutation = f'(cons {byte} {mutation})'
                if owner == 'rdfOp6233':
                    # Keep the four operands together, but compare their first
                    # differing byte before full seBytes expansion. A mismatch
                    # on the expanded site can exhaust the checker instead.
                    source = self.work / f'{module}.form'
                    original = source.read_text()
                    prefix = f'def {owner} : SeSite := se_C ib40 '
                    tail = ' so_C me_c (refl SoOp so_C) (refl MeTag me_c)'
                    self.assertEqual(original.count(prefix + old + tail), 1)
                    self.assertNotEqual(old.split()[0], new.split()[0])
                    factored = original.replace(prefix + old + tail,
                        'def tcRel (k : Nat -> Nat -> Nat -> Nat -> Nat) : Nat := k '
                        + old + '\n\n' + prefix
                        + ' '.join(f'(tcRel (fun (a b c d : Nat) => {v}))' for v in 'abcd') + tail)
                    (self.work / 'TcEdge.form').write_text(f"""import {module}

def tcLow : Nat := tcRel (fun (a b c d : Nat) => a)

theorem tcOperand : Eq Nat tcLow {old.split()[0]} :=
  (fun (prior : NList) => refl Nat {old.split()[0]}) {mutation}

theorem tcEdge : Eq NList (seBytes {owner}) {expected} :=
  (fun (low : Eq Nat tcLow {old.split()[0]}) => refl NList {expected}) tcOperand
""")
                    try:
                        source.write_text(factored)
                        self.pair('TcEdge', 'tcEdge', 'tcRel', old, new, reject='tcOperand')
                    finally:
                        source.write_text(original)
                    continue
                (self.work / 'TcEdge.form').write_text(
                    f'import {module}\n\ntheorem tcEdge :\n'
                    f'    Eq NList (seBytes {owner}) {expected} :=\n'
                    f'  (fun (prior : NList) => refl NList {expected}) {mutation}\n')
                self.pair('TcEdge', 'tcEdge', owner, old, new)

        # Also hold the measured low byte fixed and change only the next.
        # Use the complete encoding behind a lemma so that a mismatch is
        # a type error rather than exhaustion normalizing the symbolic CALL.
        (self.work / 'TcTarget.form').write_text('''import DeckFillText

def tcRead : NList := cons ibe8 (cons ib90 (cons ib41 (cons ib06 (cons ib00 nil))))
theorem tcMeasure : Eq NList (seBytes rdfOp6233) tcRead := refl NList tcRead
theorem tcLink (xs : NList) (e : Eq NList tcRead xs) : Eq NList (seBytes rdfOp6233) xs :=
  e (fun (ys : NList) => Eq NList (seBytes rdfOp6233) ys) tcMeasure

def tcExpected : NList := cons ibe8 (cons ib90 (cons ib41 (cons ib06 (cons ib00 nil))))
theorem tcTarget : Eq NList (seBytes rdfOp6233) tcExpected :=
  (fun (a b : Nat) => tcLink tcExpected (refl NList tcExpected)) ib37 ib3d
''')
        self.pair('TcTarget', 'tcTarget', 'tcExpected',
                  'ib41', 'ib37', more=(('ib41', 'ib3d'),))

    def test_trail_state(self):
        for module, proof, owner, old, new in (
            ('ChartCall', 'tkStart', 'tkRest6020', 'sePush tkFirst', 'sePush tkSecond'),
            ('ChartCall', 'tfStart', 'tfRest6201', 'sePush tfFirst', 'sePush tfSecond'),
            ('RampMode', 'ryFlagsCorrect', 'ryAllow', 'swAnd y', 'swAnd zero'),
            ('RampRead', 'ylAll', 'srLoad', '(m a)', '(m zero)'),
            ('RampStore', 'ryStore', 'srStore', 'srByte v', 'v'),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, old, new)

        (self.work / 'TcTrail.form').write_text(
            'import TrailBase\n\n'
            'theorem tcLength (r : SpMap) : Eq Nat (smEnd r) (add (r four) (r three)) :=\n'
            '  refl Nat (add (r four) (r three))\n\n'
            'theorem tcBack (j : Nat) (l : NList) : Eq NList (btList j l) (cons wcResume (cons j l)) :=\n'
            '  refl NList (cons wcResume (cons j l))\n')
        self.pair('TcTrail', 'tcLength', 'smEnd', 'r three', 'r four')
        self.pair('TcTrail', 'tcBack', 'btList', 'cons j l', 'l')

    def test_pgbytes_sites(self):
        # The outer userOk guard must skip pgBytes for modes above one.
        (self.work / 'BcGuard.form').write_text(
            'import WindowCode\n\ntheorem bcInvalid :\n'
            '    Eq NList (seBytes ewOp8079) (cons ib77 (cons ib22 nil)) :=\n'
            '  refl NList (cons ib77 (cons ib22 nil))\n')
        self.pair('BcGuard', 'bcInvalid', 'ewOp8079', 'ib22', 'ib00')

        # Pin rel32 bytes independently of target lookup and address arithmetic.
        for site, encoding, old, new in (
            (7883, '0f 84 1b 03 00 00', 'ib1b', 'ib1c'),  # empty -> success
            (7886, 'e8 e3 de ff ff', 'ibe3', 'ibe4'),  # CALL pgLimit
            (7886, 'e8 e3 de ff ff', 'ibe3', 'ibc0'),  # former displacement
            (7891, '0f 84 ff 02 00 00', 'ib02', 'ib03'),  # zero endpoint -> refusal
        ):
            with self.subTest(site=site):
                expected = 'nil'
                for byte in reversed(encoding.split()):
                    expected = f'(cons ib{byte} {expected})'
                proof = f'bcBytes{site}'
                (self.work / 'BcControl.form').write_text(
                    f'import ByteText\n\ntheorem {proof} :\n'
                    f'    Eq NList (seBytes bnOp{site}) {expected} :=\n'
                    f'  refl NList {expected}\n')
                self.pair('BcControl', proof, f'bnOp{site}', old, new)

    def test_pgbytes_body(self):
        for module, proof, owner, old, new in (
            ('Sites', 'bnField7880', 'bnOp7880', 'ibe8', 'ib70'),  # length
            ('Sites', 'bnField7884', 'bnOp7884', 'ibf8', 'ibe8'),  # address
            ('Sites', 'bnField7885', 'bnOp7885', 'ibe8', 'ib70'),  # count
            ('Sites', 'bnField7887', 'bnOp7887', 'ibd8', 'ib70'),  # spill
            ('Sites', 'bnField7888', 'bnOp7888', 'ibd8', 'ib70'),  # endpoint reload
            ('Sites', 'bnField8064', 'bnOp8064', 'ib01', 'ib00'),  # success
            ('Sites', 'bnField8067', 'bnOp8067', 'ib70 ib00', 'ib70 ib01'),  # refusal
            ('Invoke', 'bqInvoke', 'bqSetup', 'four a', 'four n'),
            ('Invoke', 'bqInvoke', 'bqSetup', 'three n', 'three a'),
            ('Invoke', 'bqInvoke', 'eoPushIp', 'ip (succ pc)', 'ip pc'),
            ('Invoke', 'bqInvoke', 'eoPushIp', 'eoBase r', 'r seven'),
            ('Invoke', 'bqInvoke', 'eoInvoke', 'seven (eoBase r)', 'eight (eoBase r)'),
            ('Restores', 'bqrFinish', 'eoOut', 'eight old', 'zero old'),
            ('Sites', 'bnField7881', 'bnOp7881', 'ib70 ib00', 'ib70 ib01'),  # zero length
            ('Sites', 'bnField7889', 'bnOp7889', 'ib70 ib00', 'ib70 ib01'),  # zero endpoint
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('Byte' + module, proof, owner, old, new)

    def test_limit_sites(self):
        # Observe bytes before address arithmetic or sign extension can consume fuel.
        for site, encoding, old, new in (
            (5960, '48 c7 c1 00 00 40 00', 'ib40', 'ib00'),  # floor
            (5964, '48 b9 00 00 00 00 00 80 00 00', 'ib80', 'ib00'),  # top
            (5971, '48 b8 00 00 00 00 00 80 00 00', 'ib80', 'ib00'),  # capacity
            (5967, '48 8b 45 f0', 'ibf0', 'ib20'),  # count
            (5978, '48 8b 4d e8', 'ibe8', 'ib20'),  # remaining room
            (5979, '48 39 c8', 'ib39', 'ib01'),  # CMP -> ADD in se_D
            (5982, '48 8b 4d f0', 'ibf0', 'ib20'),  # endpoint addend
            (5988, '48 c7 c0 00 00 00 00', 'ib20 ib00', 'ib20 ib01'),
            # Redirect each refusal edge independently.
            (5962, '72 60', 'ib60', 'ib00'),
            (5966, '73 4d', 'ib4d', 'ib00'),
            (5970, '74 3d', 'ib3d', 'ib00'),
            (5980, '77 15', 'ib15', 'ib00'),
        ):
            with self.subTest(site=site):
                expected = 'nil'
                for byte in reversed(encoding.split()):
                    expected = f'(cons ib{byte} {expected})'
                proof = f'lcBytes{site}'
                (self.work / 'LcControl.form').write_text(
                    f'import PathSites\n\ntheorem {proof} :\n'
                    f'    Eq NList (seBytes pjOp{site}) {expected} :=\n'
                    f'  refl NList {expected}\n')
                owner = 'se_D' if site == 5979 else f'pjOp{site}'
                self.pair('LcControl', proof, owner, old, new)

    def test_limit_source(self):
        # Keep literals and operations abstract to expose operand swaps directly.
        (self.work / 'LcSource.form').write_text('''import PathMeaning

theorem lcSource (lit : W64 -> Av) (ret : Av -> Ar)
    (eq lt : Av -> Av -> Ar -> Ar -> Ar) (plus sat : Av -> Av -> Av)
    (rd : Av -> Av -> (Av -> Ar) -> Ar) (wr : Av -> Av -> Av -> Ar -> Ar) (a n : Av) (s : AvMem) :
    Eq Bit (arRun (P_pgLimit Av Ar lit ret eq lt plus sat plus plus plus plus plus plus plus
      rd rd rd rd rd rd wr wr wr wr a n) s)
      (arRun (lt a (lit 0x400000) (ret (lit 0x0))
        (lt a (lit 0x800000000000)
          (eq n (lit 0x0) (ret (lit 0x0))
            (lt (sat (lit 0x800000000000) a) n (ret (lit 0x0)) (ret (plus a n))))
          (ret (lit 0x0)))) s) :=
  refl Bit (arRun (P_pgLimit Av Ar lit ret eq lt plus sat plus plus plus plus plus plus plus
    rd rd rd rd rd rd wr wr wr wr a n) s)
''')
        for old, new in (('eq count', 'eq va'), ('va) count (ret', 'va) va (ret'),
                         ('plus va count', 'plus va va')):
            with self.subTest(site=old):
                self.pair('LcSource', 'lcSource', 'P_pgLimit', old, new)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        kernel = ROOT / 'scripts/kernel'
        access = kernel / 'access'
        for directory in (ROOT / 'FormLang', kernel, access):
            for path in directory.glob('*.form'):
                shutil.copyfile(path, self.work / path.name)
        self.cut = (access / 'Cut.awk').read_text()

    def pair(self, module, proof, owner, old, new, factory=None, more=(), *, reject=None):
        # Retain the transitive bodies, without unrelated ELF header roots.
        cut = self.cut.replace('visit("InstalledKernel")', f'visit("{module}")')
        headers = 'need["geHeaders"]=need["geMagic"]=1'
        self.assertEqual(cut.count(headers), 1)
        cut = cut.replace(headers, '{}')
        for page in self.work.glob('BodySlice*.form'):
            page.unlink()
        imports = subprocess.check_output(['awk', '-v', 'root=kernel', '-v',
                                           'required=' + proof, cut], cwd=self.work, text=True)
        root = self.work / 'Control.form'
        root.write_text(imports)

        def check():
            return subprocess.run([ROOT / 'form', '--check', root.name], cwd=self.work,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=30)

        clean = check()
        self.assertEqual(clean.returncode, 0, clean.stdout)
        self.assertIn(f'checked {proof} by term', clean.stdout)
        # Change just the implementation declaration in this freshly sliced closure.
        prefix = owner if owner.startswith('theorem ') else f'def {owner}'
        [(page, line)] = [(page, line) for page in self.work.glob('BodySlice*.form')
                          for line in re.split(r'(?m)(?=^(?:def|theorem) )', page.read_text())
                          if line.startswith(prefix + ' ')]
        original = page.read_text()
        if factory:
            lifted = self.quay_factory(owner, line, *factory)
            page.write_text(page.read_text().replace(line, lifted))
            clean = check()
            self.assertEqual(clean.returncode, 0, clean.stdout)
            self.assertIn(f'checked {proof} by term', clean.stdout)
            self.assertIn('checked yqWire by term', clean.stdout)
            proof = 'yqWire'
        # Reuse the checked positive closure, never a previous mutation.
        for site, replacement in ((old, new), *more):
            with self.subTest(site=site):
                self.assertEqual(line.count(site), 1, line)
                changed = line.replace(site, replacement)
                if factory:
                    changed = self.quay_factory(owner, changed, *factory)
                page.write_text(original.replace(line, changed))
                bad = check()
                self.assertEqual(bad.returncode, 1, bad.stdout)
                self.assertNotRegex(bad.stdout.lower(), 'exhaust|budget|out of fuel|overflow|limit exceeded')
                self.assertIn(f'declaration {reject or proof} failed type checking', bad.stdout)

    def test_entry(self):
        for site, old, new in (
            (42, 'ibe0', 'ibd8'),  # CR4 ModRM
            (54, 'ib25', 'ib24'),  # far jump
            (77, 'me_b', 'me_d'),  # gate store width
            (84, 'ibe5', 'ibe4'),  # loop displacement
        ):
            with self.subTest(site=site):
                self.pair('EntrySites', f'esTy{site}', f'ee{site}', old, new)

    def test_stack_destination(self):
        self.pair('EntryPaging', 'epStack', 'eeStack', 'upd r seven', 'upd r zero')

    def test_idt_destination(self):
        self.pair('EntryRound', 'err77', 'ee77', 'eePut r w (r four)', 'eePut r w (r zero)')

    def test_window_entry(self):
        # Offsets exclude the 12-byte Multiboot header. Check one-byte
        # drift and the former linked entry points independently.
        for name, old, new in (
            ('Pages', '0x85ef', '0x85f0'), ('Pages', '0x85ef', '0x8530'),
            ('Pages', '0x85ef', '0x8553'),
            ('Ok', '0x8948', '0x8949'), ('Ok', '0x8948', '0x8889'),
            ('Ok', '0x8948', '0x88ac'),
        ):
            with self.subTest(window=name):
                self.pair('WindowAddress', 'ewaSlice' + name, 'EwTargets', old, new)

    def test_window_operands(self):
        for site, old, new in (
            (7873, 'ib70', 'ib60'),  # pgBytes prologue
            (8070, 'ib20', 'ib30'),  # userOk prologue
            (8072, 'se_zByte ib20', 'se_zByte ib28'),  # actual FRAME imm8
            (8076, 'ibe8', 'ibf0'),  # load operand
            (8077, 'ib01', 'ib02'),  # comparison immediate
            (8086, 'ibe0', 'ibe8'),  # result reload
            (8088, 'se_y ib20 so_y me_t (refl SoOp so_y) (refl MeTag me_t)',
             'se_O ib20 so_O me_l (refl SoOp so_O) (refl MeTag me_l)'),  # RET -> LEAVE
        ):
            with self.subTest(site=site):
                self.pair('WindowSites', f'esSmall{site}', f'ewOp{site}', old, new)

    def test_window_volume_sync_call(self):
        # kExit calls volumeSync at site 966, the head of ewPre862.
        self.check_prefix_call('Window862', 'ewPre862', 0, 'ib18 ib88 ib03 ib00',
                               ('ib2d ib87', 'ibf9 ib86'))

    def test_window_finish_call(self):
        # Later in the same kExit prefix, site 985 calls kFinish.
        self.check_prefix_call('Window862', 'ewPre862', 985 - 966, 'ibe9 ib00 ib02 ib00',
                               ('ib30 ib00',))

    def test_brook_fs_node_call(self):
        # fsProgram calls fsNode at site 102159, just after the argument load.
        self.check_prefix_call('BrookPageCut', 'xrPre102125', 102159 - 102158, 'ib39 ibf6 ibf9 ibff',
                               ('ib27 ibfa',))

    def check_prefix_call(self, module, prefix, offset, expected, stale):
        # Read the actual prefix encoder, not a reconstruction of its BoundUnit.
        source = (self.work / f'{module}.form').read_text()
        [body] = re.findall(rf'(?ms)^def {prefix} : SeImage :=\s*(.*?)\s+seEnd\)+$', source)
        start, *sites = body.split('(sePush ')
        self.assertEqual(start, '')
        [(slot, operands)] = re.findall(r'^\(ioCc \(se_C (\w+) ([^()\n]+)\)\)$', sites[offset].strip())
        a, b, c, d = expected.split()
        saved = 'nil'
        for pair in stale:
            lo, hi = pair.split()
            self.assertNotEqual(lo, a)
            saved = f'(cons {lo} (cons {hi} {saved}))'
        args = ' '.join(f'(earlyRel (fun (a b c d : Nat) => {v}))' for v in 'abcd')
        (self.work / 'EarlyCall.form').write_text(f'''import SystemEncoding

def earlyRel (k : Nat -> Nat -> Nat -> Nat -> Nat) : Nat := k {operands}
def earlyLow : Nat := earlyRel (fun (a b c d : Nat) => a)
def earlyCall : SeSite := se_C {slot} {args} so_C me_c (refl SoOp so_C) (refl MeTag me_c)

def earlyBytes : NList := cons ibe8 (cons {a} (cons {b} (cons {c} (cons {d} nil))))

# Check the low byte first: comparing different symbolic addresses directly
# can exhaust the checker instead of rejecting the displaced operand.
# Keep prior byte pairs in the slice for the denials below.
theorem earlyOperand : Eq Nat earlyLow {a} :=
  (fun (prior : NList) => refl Nat {a}) {saved}

theorem earlyLink (ip : Nat) (m : SpMap) :
    Eq SxSite (sePlace ip m earlyCall)
      (sxOrd so_C (m (encRel32 ip {expected})) ib20 earlyBytes) :=
  (fun (low : Eq Nat earlyLow {a}) => refl SxSite (sePlace ip m earlyCall)) earlyOperand
''')
        current = f'{a} {b}'
        self.pair('EarlyCall', 'earlyLink', 'earlyRel', current, stale[0],
                  more=[(current, pair) for pair in stale[1:]], reject='earlyOperand')

    def test_window_edges(self):
        self.pair('WindowBranches', 'ewbJmpRead', 'ewOp8079', 'ib22', 'ib23')
        self.pair('WindowBranches', 'ewbCallRead', 'ewOp8084', 'ib6b', 'ib6c')

    def test_decode_laws(self):
        for proof, owner, old, new in (
            ('dl_A', 'dcLeafA', 'ib01', 'ib00'),
            ('dl_B', 'se_B', 'ib21', 'ib20'),
            ('dl_vAlign7', 'dcLeafvAlign7', 'ib00 nil', 'ib01 nil'),
            ('dl_HNear', 'dcLeafHNear', 'so_H', 'so_I'),
            ('dl_zByte', 'dcLeafzByte', 'seValue (encS8 a)', 'seValue zero'),
            ('dl_zWord', 'dcLeafzWord', '(cons d nil)', 'nil'),
            ('dl_TWide', 'dcLeafTWide', 'g h))', 'g g))'),
            ('dl_A', 'dcNode4801', 'dcLeafA', 'dcReject'),
        ):
            with self.subTest(owner=owner):
                self.pair('DecodeLaws', proof, owner, old, new)

    def test_decode_ram(self):
        for module, proof, owner, old, new in (
            ('DecodeLook', 'dmPrefix', 'gbRead', 'r (succ x)', 'r x'),
            ('DecodeSlot', 'dmOne', 'dmStep', 'dmPort tag', 'dmPort me_i'),
            ('DecodeRebuild', 'dmRecover', 'dmMap', 'dmStep s tail', 'tail'),
            ('DecodeSlot', 'dmOne', 'dmRead', 'dmAdd (seRaw tag (gbRead b n m)) tail b', 'tail b'),
            ('DecodeRun', 'ddOne', 'ddMachine', 'siMachine b (d b c)', 'siMachine b (d zero c)'),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, old, new)


    def test_pure_assembly(self):
        for module, proof, owner, old, new in (
            ('PureCharge', 'vpFeed', 'vpKeep', 'x k', 'k x'),
            ('PureCharge', 'vpCorrect', 'vpCost', 'next (vpKeep', 'k (vpKeep'),
            ('PureCharge', 'vpAgain', 'vpSet', 'vpKeep o k x', 'vpKeep o x k'),
            ('PureRestore', 'vpBodyOk', 'vpBody', 'vpHead more', 'zero'),
            ('PureBoot', 'vpPort', 'vpBoot', 'tail r zero', 'tail zero zero'),
            ('PureJoin', 'vpSingle', 'VpPiece', 'add n sites', 'add n n'),
            ('PureWords', 'vrCost320', 'encDigit', 'mul encRadix hi', 'mul encRadix zero'),
        ):
            with self.subTest(owner=owner):
                self.pair(module, proof, owner, old, new)

    def test_pure_physical(self):
        # Decode from the tree root, leaving the subsequent bytes arbitrary.
        for proof, byte, site, owner, old, new in (
            ('pxCli', 'ibfa', 'seRaw me_K', 'vrOpfa', 'me_K', 'me_i'),
            ('pxNop', 'ib90', 'seOrd so_v (seValue zero) zero', 'vrOp90', 'ib90', 'ibfa'),
        ):
            with self.subTest(owner=owner):
                expected = f'({site} (cons {byte} nil))'
                (self.work / 'PxControl.form').write_text(
                    f'import PureTree\n\ntheorem {proof} (l : NList) :\n'
                    f'    Eq SeSite (vrDecode zero (cons {byte} l)) {expected} :=\n'
                    f'  refl SeSite {expected}\n')
                self.pair('PxControl', proof, owner, old, new)

    def test_scope_scan(self):
        (self.work / 'ScControl.form').write_text(
            'import ScopeBase\n\n'
            'theorem scRefuse (s : SpStep) (c : SpConfig) :\n'
            '    Eq Nat (vsScan s (fun (x : SpConfig) => no) one c) zero :=\n'
            '  refl Nat zero\n')
        self.pair('ScControl', 'scRefuse', 'vsScan', 'one))) zero', 'one))) one')

    def test_scope_contracts(self):
        for module, proof, owner, old, new in (
            ('Index', 'vsmStep', 'vsScan', 'gvAfter s c one', 'gvAfter s c zero'),
            ('Views', 'vsViews', 'vsProbe', 'dev irq send',
             'dev (fun (x : SpConfig) => no) send'),
            ('Views', 'vsViews', 'vsProbe', 'd b c', 'd zero c'),
            ('Index', 'vsmStep', 'VsLeast', 'gvAfter s c j', 'gvAfter s c n'),
            ('Pair', 'vsEqual', 'VsEqual', 'gvAfter t e i', 'gvAfter t e n'),
            ('Keep', 'vsTraces', 'VsTraces', 'spRun t i c', 'spRun t j c'),
            ('Keep', 'vsLoaded', 'VsLoaded', 'd b x', 'd b c'),
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('Scope' + module, proof, owner, old, new)

    def test_hoist_controls(self):
        # Skip generated import trees only. Cut retains all referenced definitions.
        for module, name in [('HoistBase', 'InstalledPure'), ('HoistInputs', 'InstalledWave')]:
            path = self.work / (module + '.form')
            edge = f'import {name}\n'
            text = path.read_text()
            self.assertEqual(text.count(edge), 1)
            path.write_text(text.replace(edge, ''))
        (self.work / 'XhControls.form').write_text('''import HoistBase

def XhStock (d : DdFetch) (l : SiImage) (plan : LrActions) (dev : GxDevice) (send : GxInterrupt)
    (c : SpConfig) (n : Nat) (root : GxPublic Nat) : Prop :=
    let p := guPermit l root;
    let t := ddStream d gePC gvAll dev guOff send;
    let s := ddStream d gePC p dev guOff send;
    let a := gvMachine gePC l plan p dev guOff send;
    let q := vsProbe d gePC dev guOff send;
    let j := vsScan t (gvTest p q) n c;
    And (VsRange d gePC l guView root p s t a q c n j)
      (Lt j n -> HaReason p (gvAfter t c j) (q (gvAfter t c j)))
theorem xhStock (d : DdFetch) (l : SiImage) (plan : LrActions) (dev : GxDevice) (send : GxInterrupt)
    (c : SpConfig) (n : Nat) (h : HrStock d l plan dev send c n) (root : GxPublic Nat) :
    XhStock d l plan dev send c n root := h root
theorem xhGuard (E : SpConfig -> Prop) (ip : SpMap) (j : Nat) (l : NList) (r m w : SpMap)
    (h : HqOutcome E ip j l r m w) (P : Prop) (bad : HqBad ip j r m w -> P)
    (ok : And (Holds (hkABI ip j r m w)) (HnGuard E ip (drTake (hkBase r)) (drTop (hkBase r)) j l r w) -> P) :
    P := h P bad ok
theorem xhInput (ip : SpMap) (j : Nat) (r m w : SpMap) (h : HqInputs ip j r m w) (P : Prop)
    (k : forall (z : Nat), Le gjRw z -> Le (fbCeil (drTop z)) wqArena -> WcStart (wjBelow (drTop z)) r ->
      WcWords r -> Eq Nat (srLoad m (r seven) eight) (ip j) -> Lt (w four) swBase -> P) : P := h P k

theorem xhBand (l u a n : Nat) : Eq Bit (gjBand l u a n) (andB (leb l a) (leb (add a n) u)) := eq_refl (gjBand l u a n)
theorem xhDeny (p : SxPermit) (c : SpConfig) (w : Bit) (a n : Nat) (h : GvDenied p c w a n) :
    And (Lt zero n) (Same (p c w a n) no) := h
theorem xhIn (j : Nat) (tail : NList) (r m w : SpMap) : Eq SpConfig (wzIn j tail r m w)
    (eoCfg wcPc (cons j tail) r m w) := refl SpConfig (wzIn j tail r m w)
theorem xhRam (j : Nat) (tail : NList) (r m w : SpMap) : Eq SpMap (gaRam (wzIn j tail r m w)) m := refl SpMap m
theorem xhMode (r : SpMap) : Eq Bit (ryWrite r) (beq (r two) one) := eq_refl (ryWrite r)
theorem xhOffset (b n : Nat) (m h : SpMap) (f : HkElse b n m h) (P : Prop)
    (ok : Eq NList (gbRead b n h) (gbRead b n m) -> P)
    (bad : forall (i : Nat), Lt i n -> Same (beq (h (add b i)) (m (add b i))) no -> P) : P := f P ok bad
theorem xhObserve (s : SpStep) (q : GvProbe) (c : SpConfig) (n : Nat) (h : HrRequests s q c n)
    (i : Nat) (lt : Lt i n) (t : MeTag) (x y k : Nat)
    (e : Eq GvAsk (q (gvAfter s c i)) (gvTry t x y k)) :
    And (HaAccess no x (meRead t k)) (HaAccess yes y (meWrite t k)) := h i lt t x y k e
theorem xhScan (s : SpStep) (c : SpConfig) (u : Nat) (v : SpConfig) :
    Eq Bit (hkNext s c u v) (beq (gaRam (gvAfter s v one) u) (gaRam c u)) := eq_refl (hkNext s c u v)
theorem xhLeast (s : SpStep) (f : SpConfig -> Bit) (c : SpConfig) (n j : Nat) (h : VsLeast s f c n j) :
    And (Le j n) (And (GvClear s f c j) (Lt j n -> Same (f (gvAfter s c j)) no)) := h
theorem xhWidth (x y : Nat) : Eq Bit (avTest x y) (leb (succ x) y) := eq_refl (avTest x y)
theorem xhInvalid (ip : SpMap) (j : Nat) (r m w : SpMap) (h : HqBad ip j r m w) (entry : HqInputs ip j r m w) :
    Falsity := h Falsity (fun (bad : Same (hkABI ip j r m w) no) (deny : HqInputs ip j r m w -> Falsity) => deny entry)
theorem xhCall (d : DdFetch) (l : SiImage) (plan : LrActions) (dev : GxDevice) (send : GxInterrupt)
    (boot : SpConfig) (h : HqCalls d l plan dev send boot) (j : Nat) (tail : NList) (r m w : SpMap)
    (entry : Eq SpConfig boot (wzIn j tail r m w)) : Or (HqFault l d dev guOff send boot zero)
      (And (GdLoaded gePC l (wzIn j tail r m w)) (HqOutcome (HqEdge d l plan dev send boot zero (wzIn j tail r m w))
        (siIp gePC l) j tail r m w)) := h zero j tail r m w entry
''')
        # Binder changes deliberately detach a witness from its original input.
        # Apply the eliminator at that input, not a normalized boot execution.
        for module, proof, owner, old, new in (
            ('XhControls', 'xhBand', 'gjBand', 'leb lower a', 'leb upper a'),
            ('XhControls', 'xhBand', 'gjBand', 'a n) upper', 'a n) lower'),
            ('XhControls', 'xhObserve', 'HrRequests', 't c i', 't c n'),
            ('XhControls', 'xhObserve', 'HrRequests', 'probe (gvAfter t c i)', 'probe c'),
            ('XhControls', 'xhBand', 'gjBand', 'add a n', 'add a a'),
            ('HarborUse', 'hauUse', 'haShape', 'andB dir', 'andB yes'),
            ('XhControls', 'xhDeny', 'GvDenied', 'p c w a n', 'p c w n a'),
            ('XhControls', 'xhMode', 'ryWrite', 'r two', 'r one'),
            ('HavenMap', 'hnPrefix', 'TrPrefix', 'A (aiBase z)', 'A z'),
            ('HavenEnd', 'hnDone', 'HnDone', 'v zero', 'v eight'),
            ('HavenEnd', 'hnDone', 'HnDone', 'ib38', 'ib30'),
            ('HawkHit', 'hkHit', 'HkHit', 'Le dst u', 'Le src u'),
            ('HawkHit', 'hkHit', 'HkHit', 'add dst', 'add src'),
            ('XhControls', 'xhOffset', 'HkElse', 'h (add b i)', 'h i'),
            ('XhControls', 'xhLeast', 'VsLeast', 's c j', 's c n'),
            ('XhControls', 'xhScan', 'hkNext', 's v one', 's c one'),
            ('HawkABI', 'hkSaved', 'hkIP', 'r seven', 'r eight'),
            ('XhControls', 'xhWidth', 'avTest', 'leb (succ a) b', 'leb a b'),
            ('HullBase', 'hcHere', 'hcTest', 'avTest x n256', 'avTest x eight'),
            ('HullLoad', 'hcLoad', 'gbLoad', 'put (succ x)', 'put x'),
            ('HullPrefix', 'hcPrefix', 'VsLoaded', 'spRun t i c', 'spRun t j c'),
            ('XhControls', 'xhIn', 'wzIn', 'cons j l', 'cons zero l'),
            ('XhControls', 'xhRam', 'wzIn', 'l) r m w', 'l) r w m'),
            ('XhControls', 'xhInvalid', 'HqBad', 'And (Same (hkABI ip j', 'forall (i : Nat), And (Same (hkABI ip i'),
            ('XhControls', 'xhCall', 'HqCalls', '(tail : NList) (r m w : SpMap),', '(r m w : SpMap), let tail := nil;'),
            ('XhControls', 'xhGuard', 'HqOutcome', 'Or (HqBad', 'forall (r : SpMap), Or (HqBad'),
            ('XhControls', 'xhStock', 'HrStock', 'forall (root : GxPublic Nat)', 'forall (n : Nat) (root : GxPublic Nat)'),
            ('XhControls', 'xhInput', 'HqInputs', 'forall (P : Prop)', 'forall (swBase : Nat) (P : Prop)'),
        ):
            with self.subTest(proof=proof, owner=owner, site=old):
                self.pair(module, proof, owner, old, new)

if __name__ == '__main__':
    unittest.main()
