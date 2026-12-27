"""Check real entry and compiled window bodies without running the publisher."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class CompiledControls(unittest.TestCase):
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
    (a : DfAllowed y e) (mode : DmMode e) (entry : FjIn ip d ib20 (add raFill ib20) r m)
    (ram : RyRam m) (run : RzRun s c (eoCfg rdTake (cons (add raFill ib20) l) r m w))
    (k : forall (f : Nat), Lt f swBase -> DuOut s d ib20 (add raFill ib20) (r eight) (drHi g) l w m
      (eoCfg rdTake (cons (add raFill ib20) l) r m w) f -> P) : P :=
  h y e l r m a mode entry ram run (fun (f : Nat) (fit : Lt f swBase) => k f fit)

theorem xdCall (ip : SpMap) (pc dst : Nat) (l : NList) (r m w : SpMap) :
    Eq SpConfig (dkInto ip pc dst l r m w)
      (eoCfg dst (cons (succ pc) l) (eoInvoke r) (eoPushIp r m ip pc) w) :=
  refl SpConfig (dkInto ip pc dst l r m w)
''')
        for module, proof, owner, old, new in (
            ('DeckMakeSites', 'rdmField5763', 'rdmOp5763', 'ib09', 'ib08'),
            ('DeckFillSites', 'rdfField6203', 'rdfOp6203', 'ibe8', 'ibe0'),
            ('DeckFillSites', 'rdfField6205', 'rdfOp6205', 'ibe8', 'ibe0'),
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
             '(forall (f : Nat), Lt f swBase -> DuOut s d ib20 back (r eight) (drHi g) l w m '
             '(eoCfg rdTake (cons back l) r m w) f -> P) -> ', ''),
            ('XdControls', 'xdCall', 'dkInto', 'succ pc', 'succ dst'),
            ('XdControls', 'xdCall', 'dkInto', 'm ip pc', 'm ip dst'),
        ):
            with self.subTest(proof=proof, owner=owner, site=old):
                self.pair(module, proof, owner, old, new)

    def test_flight_fields(self):
        for site, old, new in (
            (5982, 'ibe8', 'ibe0'),  # root spill
            (5987, 'ib27', 'ib26'),  # initial shift
            (5996, 'ibe0', 'ib60'),  # shift count reload
            (5998, 'ibd8', 'ibd0'),  # shifted value store
            (6000, 'ibff', 'ibfe'),  # index mask
            (6004, 'ib08', 'ib04'),  # slot stride
            (6014, 'ibd0', 'ib60'),  # effective address store
            (6016, 'ib0c', 'ib0b'),  # leaf test
            (6021, 'ibc8', 'ibc0'),  # lookup result store
            (6050, 'ibf0', 'ib60'),  # create argument
            (6051, 'ib60 ib00', 'ib60 ib01'),  # create == 0
        ):
            with self.subTest(site=site):
                module, prefix = ('FlightTurnSites', 'ft') if site >= 6050 else ('FlightSites', 'fc')
                self.pair(module, f'{prefix}Field{site}', f'{prefix}Op{site}', old, new)

    def test_flight_bytes(self):
        for site, owner, encoding, old, new in (
            (5997, 'se_2', '48 d3 e8', 'ibe8', 'ibe0'),  # SHR -> SHL
            (6001, 'se_B', '48 21 c8', 'ib21', 'ib09'),  # AND -> OR
            (6020, 'se_qBase', '48 8b 00', 'ib48', 'ib40'),  # narrow read
            (6024, 'se_D', '48 39 c8', 'ib39', 'ib01'),  # zero comparison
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
            ('Slot', 'sn', 7856, 'ib04', 'ib00'),  # initial mask
            ('Slot', 'sn', 7858, 'ibe0', 'ibd0'),  # mode
            ('Slot', 'sn', 7859, 'ib02', 'ib01'),
            ('Slot', 'sn', 7862, 'ib05', 'ib04'),
            ('Slot', 'sn', 7868, 'ib07', 'ib05'),
            ('Slot', 'sn', 7873, 'ibd0', 'ibc0'),  # cursor
            ('Rim', 'rn', 7878, 'ibd0', 'ibc0'),  # walk argument
            ('Refill', 'rf', 7917, 'ibd0', 'ibc8'),
            ('Refill', 'rf', 7918, 'ibc8', 'ib00'),
            ('Refill', 'rf', 7919, 'ibc0', 'ib00'),
            ('Refill', 'rf', 7920, 'ibb0', 'ib00'),
            ('Rights', 'ru', 7947, 'ibb8', 'ibb0'),  # required permissions
            ('Rights', 'ru', 7951, 'ib10', 'ib20'),  # page stride
        ):
            with self.subTest(site=site):
                self.pair(module + 'Sites', f'{prefix}Field{site}', f'{prefix}Op{site}', old, new)

    def test_trail_edges(self):
        # Pin the encoded displacements separately from the chart destinations.
        # Proof identifiers retain the original ordinals. The scan calls
        # are now at sites 7871 and 7912. Also reject each prior target.
        for module, owner, encoding, old, new in (
            ('RimText', 'rnOp7880', 'e8 50 df ff ff', 'ib50', 'ib00'),
            ('RimText', 'rnOp7880', 'e8 50 df ff ff', 'ib50', 'ib2d'),
            ('RefillText', 'rfOp7921', 'e8 84 e1 ff ff', 'ib84', 'ib00'),
            ('RefillText', 'rfOp7921', 'e8 84 e1 ff ff', 'ib84', 'ib61'),
            ('RightsText', 'ruOp7949', '0f 85 52 01 00 00', 'ib52', 'ib00'),
            ('RightsText', 'ruOp7954', 'e9 8f fe ff ff', 'ib8f', 'ib00'),
            # The call at 0x1068c8 now targets 0x168699. Keep both historical
            # allocator displacements and the earlier low-only call.
            ('DeckFillText', 'rdfOp6188', 'e8 cc 1d 06 00',
             'ibcc ib1d ib06 ib00', 'ib91 ib1b ib06 ib00'),
            ('DeckFillText', 'rdfOp6188', 'e8 cc 1d 06 00',
             'ibcc ib1d ib06 ib00', 'ib7c ib1b ib06 ib00'),
            ('DeckFillText', 'rdfOp6188', 'e8 cc 1d 06 00',
             'ibcc ib1d ib06 ib00', 'ib15 ibfc ibff ibff'),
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
                if owner == 'rdfOp6188':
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

theorem tcOperand : Eq Nat tcLow ibcc :=
  (fun (prior : NList) => refl Nat ibcc) {mutation}

theorem tcEdge : Eq NList (seBytes {owner}) {expected} :=
  (fun (low : Eq Nat tcLow ibcc) => refl NList {expected}) tcOperand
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

    def test_trail_state(self):
        for module, proof, owner, old, new in (
            ('ChartCall', 'tkStart', 'tkRest5975', 'sePush tkFirst', 'sePush tkSecond'),
            ('ChartCall', 'tfStart', 'tfRest6156', 'sePush tfFirst', 'sePush tfSecond'),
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
            '    Eq NList (seBytes ewOp8043) (cons ib77 (cons ib22 nil)) :=\n'
            '  refl NList (cons ib77 (cons ib22 nil))\n')
        self.pair('BcGuard', 'bcInvalid', 'ewOp8043', 'ib22', 'ib00')

        # Pin rel32 bytes independently of target lookup and address arithmetic.
        for site, encoding, old, new in (
            (7847, '0f 84 1b 03 00 00', 'ib1b', 'ib1c'),  # empty -> success
            (7850, 'e8 e3 de ff ff', 'ibe3', 'ibe4'),  # CALL pgLimit
            (7850, 'e8 e3 de ff ff', 'ibe3', 'ibc0'),  # former displacement
            (7855, '0f 84 ff 02 00 00', 'ib02', 'ib03'),  # zero endpoint -> refusal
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
            ('Sites', 'bnField7844', 'bnOp7844', 'ibe8', 'ib70'),  # length
            ('Sites', 'bnField7848', 'bnOp7848', 'ibf8', 'ibe8'),  # address
            ('Sites', 'bnField7849', 'bnOp7849', 'ibe8', 'ib70'),  # count
            ('Sites', 'bnField7851', 'bnOp7851', 'ibd8', 'ib70'),  # spill
            ('Sites', 'bnField7852', 'bnOp7852', 'ibd8', 'ib70'),  # endpoint reload
            ('Sites', 'bnField8028', 'bnOp8028', 'ib01', 'ib00'),  # success
            ('Sites', 'bnField8031', 'bnOp8031', 'ib70 ib00', 'ib70 ib01'),  # refusal
            ('Invoke', 'bqInvoke', 'bqSetup', 'four a', 'four n'),
            ('Invoke', 'bqInvoke', 'bqSetup', 'three n', 'three a'),
            ('Invoke', 'bqInvoke', 'eoPushIp', 'ip (succ pc)', 'ip pc'),
            ('Invoke', 'bqInvoke', 'eoPushIp', 'eoBase r', 'r seven'),
            ('Invoke', 'bqInvoke', 'eoInvoke', 'seven (eoBase r)', 'eight (eoBase r)'),
            ('Restores', 'bqrFinish', 'eoOut', 'eight old', 'zero old'),
            ('Sites', 'bnField7845', 'bnOp7845', 'ib70 ib00', 'ib70 ib01'),  # zero length
            ('Sites', 'bnField7853', 'bnOp7853', 'ib70 ib00', 'ib70 ib01'),  # zero endpoint
        ):
            with self.subTest(owner=owner, site=old):
                self.pair('Byte' + module, proof, owner, old, new)

    def test_limit_sites(self):
        # Observe bytes before address arithmetic or sign extension can consume fuel.
        for site, encoding, old, new in (
            (5915, '48 c7 c1 00 00 40 00', 'ib40', 'ib00'),  # floor
            (5919, '48 b9 00 00 00 00 00 80 00 00', 'ib80', 'ib00'),  # top
            (5926, '48 b8 00 00 00 00 00 80 00 00', 'ib80', 'ib00'),  # capacity
            (5922, '48 8b 45 f0', 'ibf0', 'ib20'),  # count
            (5933, '48 8b 4d e8', 'ibe8', 'ib20'),  # remaining room
            (5934, '48 39 c8', 'ib39', 'ib01'),  # CMP -> ADD in se_D
            (5937, '48 8b 4d f0', 'ibf0', 'ib20'),  # endpoint addend
            (5943, '48 c7 c0 00 00 00 00', 'ib20 ib00', 'ib20 ib01'),
            # Redirect each refusal edge independently.
            (5917, '72 60', 'ib60', 'ib00'),
            (5921, '73 4d', 'ib4d', 'ib00'),
            (5925, '74 3d', 'ib3d', 'ib00'),
            (5935, '77 15', 'ib15', 'ib00'),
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
                owner = 'se_D' if site == 5934 else f'pjOp{site}'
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

    def pair(self, module, proof, owner, old, new, *, reject=None):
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
        [(page, line)] = [(page, line) for page in self.work.glob('BodySlice*.form')
                          for line in re.split(r'(?m)(?=^(?:def|theorem) )', page.read_text())
                          if line.startswith(f'def {owner} ')]
        self.assertEqual(line.count(old), 1, line)
        page.write_text(page.read_text().replace(line, line.replace(old, new)))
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
            ('Pages', '0x8530', '0x8531'), ('Pages', '0x8530', '0x8553'),
            ('Ok', '0x8889', '0x888a'), ('Ok', '0x8889', '0x88ac'),
        ):
            with self.subTest(window=name):
                self.pair('WindowAddress', 'ewaSlice' + name, 'EwTargets', old, new)

    def test_window_operands(self):
        for site, old, new in (
            (7837, 'ib70', 'ib60'),  # pgBytes prologue
            (8034, 'ib20', 'ib30'),  # userOk prologue
            (8036, 'se_zByte ib20', 'se_zByte ib28'),  # actual FRAME imm8
            (8040, 'ibe8', 'ibf0'),  # load operand
            (8041, 'ib01', 'ib02'),  # comparison immediate
            (8050, 'ibe0', 'ibe8'),  # result reload
            (8052, 'se_y ib20 so_y me_t (refl SoOp so_y) (refl MeTag me_t)',
             'se_O ib20 so_O me_l (refl SoOp so_O) (refl MeTag me_l)'),  # RET -> LEAVE
        ):
            with self.subTest(site=site):
                self.pair('WindowSites', f'esSmall{site}', f'ewOp{site}', old, new)

    def test_window_edges(self):
        self.pair('WindowBranches', 'ewbJmpRead', 'ewOp8043', 'ib22', 'ib23')
        self.pair('WindowBranches', 'ewbCallRead', 'ewOp8048', 'ib6b', 'ib6c')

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

if __name__ == '__main__':
    unittest.main()
