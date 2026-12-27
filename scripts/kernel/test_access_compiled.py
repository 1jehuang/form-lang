"""Check real entry and compiled window bodies without running the publisher."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class CompiledControls(unittest.TestCase):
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
             '(orB (qzBetween (alLit 0x15c9) (alLit 0x1f6e) pc) (qzBetween (alLit 0x185e2) (alLit 0x187f0) pc)))',
             [(hex(edge), hex(edge + delta)) for edge, delta in (
                 (0x34d, -1), (0x3dd, 1), (0x3e0, -1), (0x15c9, 1), (0x1f6e, -1), (0x185e2, 1), (0x187f0, -1))]),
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

    def test_brook_edges(self):
        # Observe the displacement byte directly, not by normalizing a linked image.
        for slab, prefix, sites in (
            ('Page', 'xr', [(99992, '4d'), (100000, '2b'), (100008, '09')]),
            ('Link', 'xl', [(100024, '17'), (100027, '56'), (100035, '09')]),
            ('Check', 'xc', [(100061, '04'), (100065, '26'), (100069, '0f'), (100077, 'e9'),
                             (100081, 'd2'), (100085, 'c1'), (100097, '8c'), (100107, '64'),
                             (100111, '69'), (100116, '3f')]),
            # Check call, reject PC, fallback, cycle, link call and bad link.
            ('Take', 'xh', [(100228, '19'), (100233, '20'), (100237, 'fd'), (100247, '7f'),
                            (100254, 'c8'), (100267, '17'), (100272, '7f')]),
            # Commit, exhausted cursor, zero and low allocator calls.
            ('Tail', 'xt', [(100279, '40'), (100283, '49'), (100297, 'f7'), (100301, 'ff')]),
        ):
            for site, byte in sites:
                with self.subTest(site=site):
                    owner = f'{prefix}Op{site}'
                    proof = f'ybEdge{site}'
                    value = f'(gfTail (seBytes {owner}))'
                    if site in (100061, 100065, 100069, 100077, 100081, 100085, 100097,
                                100233, 100237, 100254):  # two-byte near Jcc opcode
                        value = f'(gfTail {value})'
                    (self.work / 'YbEdge.form').write_text(
                        f'import Brook{slab}Text\nimport GlobalFetch\n\n'
                        f'theorem {proof} : Eq Nat (gfHead {value}) ib{byte} := eq_refl ib{byte}\n')
                    if site in (100297, 100301):
                        high = 'ib7e' if site == 100297 else 'ibdc'
                        self.pair('YbEdge', proof, owner,
                                  f'se_C ib30 ib{byte} {high} ibf9 ibff so_C me_c '
                                  '(refl SoOp so_C) (refl MeTag me_c)',
                                  f'seRaw me_c (cons ibe8 (cons ib02 (cons {high} '
                                  '(cons ibf9 (cons ibff nil)))))')
                    else:
                        self.pair('YbEdge', proof, owner, 'ib' + byte, 'ib02')

    def test_brook_fields(self):
        for slab, prefix, site, old, new in (
            ('Check', 'xc', 100047, 'ib08', 'ib10'),  # head
            ('Check', 'xc', 100050, 'ib10', 'ib08'),  # cursor
            ('Check', 'xc', 100053, 'ib18', 'ib10'),  # limit
            ('Check', 'xc', 100056, 'ib20', 'ib18'),  # free
            ('Take', 'xh', 100222, 'ib30', 'ib20'),  # frame
            ('Take', 'xh', 100275, 'ib08', 'ib10'),  # publish next
            ('Tail', 'xt', 100278, 'ib20', 'ib18'),  # debit free
            ('Tail', 'xt', 100294, 'ib10', 'ib08'),  # advance cursor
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
             'se_P ib30 ib41 ib64 ib0c ib00 so_P me_e (refl SoOp so_P) (refl MeTag me_e)',
             'seRaw me_e (cons ib48 (cons ib8d (cons ib05 (cons ib42 (cons ib64 (cons ib0c (cons ib00 nil)))))))'),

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
             '(forall (f : Nat), Lt f swBase -> DuOut s d ib30 back (r eight) (drHi g) l w m '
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
