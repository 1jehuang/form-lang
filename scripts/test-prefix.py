#!/usr/bin/env python3
"""Check real prefix roots and type-correct semantic mutations in isolation."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

LIB = Path(__file__).resolve().parents[1] / 'FormLang'
PROGRAM = '''import ProgramTrafficLaws
import Program

registers x y sum
sum = x + y
def rgSpec : ProgSpec := fun (s : ProgState) =>
  prOutcome (prSet s two (prAdd (prRead s zero) (prRead s one))) (mk one zero zero zero zero)
theorem rgCorrect : Satisfies rgSpec @image := prStraight rgSpec

def rgInput (x y : N) : ProgState := prInit (prSet (prSet prZero zero x) one y) three
def rgSum (x y : N) : PxTrace := pxImage @image one (rgInput x y)
theorem rgArithmetic (x y : N) : Eq ProgState (pxFinal (rgSum x y))
  (prSet (rgInput x y) two (prAdd (prRead (rgInput x y) zero) (prRead (rgInput x y) one))) := eq_refl (pxFinal (rgSum x y))
theorem rgExit : Eq PxStatus (pxStatus (prDecode @image) (rgSum nz nz)) pxDone := eq_refl pxDone
theorem rgPause : Eq PxStatus (pxStatus pxSample (pxSampleRun three)) pxPause := eq_refl pxPause
theorem rgFault : Eq PxStatus (pxStatus pxSample (pxSampleRun four)) pxStuck := eq_refl pxStuck
theorem rgVisits : Eq Nat (pxCount (pxSampleRun four)) three := eq_refl three
'''
SYSTEM = '''import MachineEventLaws
import SystemPrefixLaws
import EffectTapeLaws

# A supplied evaluator completes two qwords before retry, then one before fault.
def rgMap : SpMap := fun (i : Nat) => zero
def rgState : SpState := spstate rgMap rgMap rgMap
def rgStart : SpConfig := spconfig zero nil rgState no no
def rgPost : SpState := spstate (fun (i : Nat) => two) rgMap rgMap
def rgRetry : SpConfig := spconfig zero nil rgPost no no
def rgBad : SpConfig := spconfig zero nil rgPost yes yes
def rgFetch : SpFetch := fun (pc : Nat) => spins me_Q nil
def rgEval : SpEval := fun (c : SpConfig) (t : MeTag) (a : NList) =>
  spconfigRec (fun (x : SpConfig) => SpResult)
    (fun (pc : Nat) (l : NList) (s : SpState) (b f : Bit) =>
      spstateRec (fun (y : SpState) => SpResult) (fun (r h w : SpMap) =>
        pick SpResult (isZero (r zero)) (spresult rgPost two zero no no yes)
          (spresult rgPost one zero no yes no)) s) c
def rgEnv : SpEnv := fun (c : SpConfig) => spEdge no me_I nil zero rgStart
def rgRun : SpHistory := spRun (spMachine rgFetch rgEval (fun (c : SpConfig) => no) rgEnv) three rgStart
def rgExpected : SpHistory := spMore rgStart no me_Q nil two (spMore rgRetry no me_Q nil one (spEnd rgBad))
theorem rgPartial : Eq SpHistory rgRun rgExpected := eq_refl rgExpected
theorem rgBytes : Eq Nat (spTotal meWrite rgRun) (mul (succ seven) three) := eq_refl (mul (succ seven) three)
theorem rgInterrupt : Eq SpTick (spMachine rgFetch rgEval (fun (c : SpConfig) => yes) rgEnv rgRetry)
  (spEdge yes me_I nil zero rgStart) := eq_refl (spEdge yes me_I nil zero rgStart)
def rgTape : EtTape := etCons me_c (etCons me_M (etCons me_U etNil))
theorem rgMixed : etCheck rgTape two three two (add meWord two) zero meWord zero one one zero := etRefl rgTape two
'''


OBSERVATION = '''import SystemSpaceLaws
import SystemAccessLaws

# The resolver must see the actual successor, not the source configuration.
theorem rgSuccessor (resolve : SaResolve) (c d : SpConfig) (b : Bit) (t : MeTag)
  (a : NList) (k : Nat) : Eq SaTrace (saObserve resolve c b t a k d)
  (saProgressRec (fun (x : SaProgress) => SaTrace)
    (fun (f : SaAddr) => saFull f t k saEnd)
    (fun (f : SaAddr) (n : Nat) (attempt : Bit) => saPartial f t k n attempt saEnd)
    (resolve c b t a k d)) := eq_refl (saObserve resolve c b t a k d)
'''

DEPENDENCY = '''import SystemDependencyLaws

theorem rgCut (plan : SdPlan) (w : SdWitness) :
  Eq Nat (sdCuts (sdExpand plan zero w)) one := eq_refl one
'''

MUTATIONS = {
    'ProgramAccount': [
        ('ProgramAccount', 'pxImage im n s', 'pxImage im zero s', 'paAccounted'),
    ],
    'AccountSum': [
        ('ProgramCharge', 'pcPlain : Cost := mk one', 'pcPlain : Cost := mk two', 'pcScalarLaw'),
        ('AccountSum', 'result = x + y', 'result = x + x', 'resultCorrect'),
        ('AccountSum', 'Eq Nat one (puCount puScalarRead', 'Eq Nat two (puCount puScalarRead', 'paReadY'),
    ],
    'SystemSettlementLaws': [
        ('SystemSettlement', 'sdBill f g t', 'sdBill f (fun (id : Nat) (a : NList) => zero) t', 'sdDemoCharge'),
        ('SystemSettlementLaws', '(sdDemo three) sdDemoClosed', '(sdDemo two) sdDemoClosed', 'sdDemoCharge'),
    ],
    'SystemAccount': [
        ('SystemAccount', 'sdConserve f g plan d code h', 'sdConserve f g plan d code (spRun step zero c)', 'sqDerive'),
    ],
    'ProgramUseLaws': [
        ('ProgramUse', 'add (puHit role k f) r', 'add (puHit role zero f) r', 'puRoleReplayCorrect'),
    ],
    'ProgramProgressLaws': [
        ('ProgramProgress', 'pxObserve p (succ b)', 'pxObserve p b', 'ppWork'),
    ],
    'SystemRelativeLaws': [
        ('SystemRelative', '(swAdd ip) a', '(swAdd zero) a', 'encForward8'),
    ],
    'SystemLinkLaws': [
        ('SystemLink', 'tail (siCount b (seBytes s)) ip', 'tail b ip', 'seLookupStart'),
    ],
    'SystemEncodingLaws': [
        ('SystemEncoding', 'encRel32 ip a b c d)) fslot (cons ibe8',
         'encRel32 ip b a c d)) fslot (cons ibe8', 'selCallOperand'),
        ('SystemEncoding', 'so_y (seValue zero) fslot (cons ibc3',
         'so_y (seValue zero) fslot (cons ibc2', 'selLinked'),
    ],
    'SystemText': [
        ('SystemText', 'siJoin (siBytes s) r', 'siJoin r (siBytes s)', 'siTextAppend'),
    ],
    'SystemImageLaws': [
        ('SystemImage', 'tail (siNext b s) i', 'tail b i', 'siAdvance'),
        ('SystemImageLaws', 'siMachine two siPair', 'siMachine one siPair', 'siCall'),
    ],
    'ProgramFootprintLaws': [
        ('ProgramFootprint', 'natSub y x', 'natSub x y', 'pxConservation'),
    ],
    'SystemUseLaws': [
        ('SystemUse', 'v c b t a k rd r', 'v c b t a k rd zero', 'suDecompose'),
    ],
    'SystemDependencyLaws': [
        ('SystemDependency', 'add v (add (price t k) u)', 'add v (price t k)', 'sdConserve'),
    ],
    'RegressionDependency': [
        ('SystemDependency', 'sdCount zero one', 'sdCount zero zero', 'rgCut'),
    ],
    'ProgramPrefixBounds': [
        ('ProgramPrefixContracts', 'Eq Cost (pxBill t) c -> G', 'Eq Cost (pxBill t) (pxBill t) -> G', 'pxWithin'),
        ('ProgramPrefixBounds', 'pxBill (pxImage im n s)', 'pxBill (pxImage im zero s)', 'pxWithin'),
    ],
    'SystemWordLaws': [
        ('SystemWord', '=> swInc r', '=> r', 'sw_bits_val'),
    ],
    'SystemBitsLaws': [
        ('SystemBits', 'natMod n sbxWidth', 'natMod n seven', 'sbxPeriod'),
    ],
    'SystemRamLaws': [
        ('SystemRam', 'shrK eight', 'shrK seven', 'srHigh'),
    ],
    'SystemModelLaws': [
        ('SystemExec', 'sxStore me_a sxData one', 'sxStore me_j sxData one', 'sxMeter'),
    ],
    'SystemExample': [
        ('SystemModel', 'spstate out (srStore', 'spstate r (srStore', 'exReturned'),
    ],
    'SystemExecFrame': [
        ('SystemModel', 'srStore m p (meWrite t k)', 'srStore m p (meRead t k)', 'sxOn_frame'),
    ],
    'SystemProgressLaws': [
        ('SystemProgress', 'spTotal meStep', 'spTotal meRead', 'spPrefixTicks'),
    ],
    'SystemRegistersLaws': [
        ('SystemRegisters', 'row sorg_012 sorg_02cz)  # F', 'row sorg_01 sorg_02cz)  # F', 'sorgDivHigh'),
    ],
    'RegressionObservation': [
        ('SystemSpace', 'natSub y x', 'natSub x y', 'spaceConservation'),
        ('SystemSpace', '=> r i))', '=> r zero))', 'spaceUpper'),
        ('SystemAccess', '=> notB ok)', '=> ok)', 'saConservation'),
        ('SystemAccess', '(saByte i w p no z)', 'z', 'saOutFault'),
        ('SystemAccess', 'obs c b t a k (saStart h)', 'obs c b t a k c', 'saEdgeCharge'),
        ('SystemAccess', 'resolve c b t a k d', 'resolve c b t a k c', 'rgSuccessor'),
    ],
    'RegressionProgram': [
        ('ProgramPrefix', 'costAdd (pcEntry f) r', 'r', 'pxReplay'),
        ('ProgramTraffic', 'two four)) (succ seven)', 'two four)) seven', 'pxLoadWidth'),
    ],
    'RegressionSystem': [
        ('SystemPrefix', 'add r (f t k)', 'add r (f t (succ k))', 'spPartial'),
        ('MachineEvent', 'meRow zero (mul meWord k)', 'meRow zero k', 'meWidth_Q'),
        ('MachineEvent', 'one zero meWord zero) # c', 'one zero zero zero) # c', 'meWidth_c'),
        ('EffectTape', '(etSum mePop k t)', '(etSum meRead k t)', 'etSampleCheck'),
        ('SystemPrefix', 'spEdge yes t a k d', 'spEdge b t a k d', 'rgInterrupt'),
        ('SystemPrefix', 'stack s yes yes)\n    (pick', 'stack s yes no)\n    (pick', 'rgPartial'),
    ],
}


def stage(directory, name, text=None):
    path = directory / (name + '.form')
    if path.exists():
        return
    if text is None:
        text = (LIB / path.name).read_text()
    path.write_text(text)
    for dep in re.findall(r'^import +(\w+)', text, re.M):
        stage(directory, dep)


def check(form, directory, root, failure=None):
    start = time.monotonic()
    result = subprocess.run([form, '--check', root + '.form'], cwd=directory,
                            capture_output=True, text=True, timeout=120)
    expected = f'declaration {failure} failed type checking\n' if failure else ''
    if result.returncode != int(bool(failure)) or not re.fullmatch(
            (r'(?:\w+\.form:[1-9]\d*: )?' if failure else '') + re.escape(expected), result.stderr):
        raise SystemExit(f'{root}: expected {failure or "acceptance"}, got {result.returncode}: {result.stderr}')
    print(f'{root}: {failure or "accepted"} ({time.monotonic() - start:.3f}s)')


def main():
    form = Path(sys.argv[1] if len(sys.argv) > 1 else './form').resolve()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for model in ('ProgramPrefix', 'ProgramTraffic', 'MachineEvent', 'EffectTape',
                      'SystemPrefix', 'SystemSpace', 'SystemAccess'):
            for root in (model, model + 'Laws'):
                stage(directory, root)
                check(form, directory, root)
        for root in ('ProgramPrefixContracts', 'SystemWord', 'SystemBits', 'SystemRam', 'SystemExec', 'SystemModel',
                     'SystemProgress', 'SystemRegisters', 'SystemImage', 'ProgramFootprint',
                     'SystemUse', 'SystemDependency', 'SystemSettlement', 'ProgramUse', 'ProgramProgress',
                     'SystemRelative', 'SystemLink', 'SystemEncoding'):
            stage(directory, root)
            check(form, directory, root)
        fixtures = {'RegressionProgram': PROGRAM, 'RegressionSystem': SYSTEM,
                    'RegressionObservation': OBSERVATION, 'RegressionDependency': DEPENDENCY}
        for root in MUTATIONS:
            stage(directory, root, fixtures.get(root))
            check(form, directory, root)
            for module, before, after, failure in MUTATIONS[root]:
                path = directory / (module + '.form')
                original = path.read_text()
                if original.count(before) != 1:
                    raise SystemExit(f'{module}: expected one occurrence of {before!r}')
                path.write_text(original.replace(before, after))
                try:
                    check(form, directory, root, failure)
                finally:
                    path.write_text(original)
            check(form, directory, root)


if __name__ == '__main__':
    main()
