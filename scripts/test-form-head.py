"""Exercise kernel conversion via --check, never the output evaluator."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = '''import Native
inductive Chain (A B : Type) : Type1 where
  | end (x : A) : Chain A B
  | link (b : B) (tail : Chain A B) : Chain A B
def chain : Chain Bit Nat := Chain_link Bit Nat zero (Chain_end Bit Nat no)
def folded : Bit := Chain_fold Bit Nat chain Bit (fun (x : Bit) => x)
  (fun (n : Nat) (r : Bit) => pick Bit (isZero n) (pick Bit r no yes) r)
inductive Mark (I : Type) : I -> Type1 where | at (i : I) : Mark I i
def indexed : Bit := Mark_fold Bit yes (Mark_at Bit yes) (fun (i : Bit) => Bit) (fun (i : Bit) => i)
def keep : Truth -> Bit -> Bit := fun (t : Truth) (b : Bit) => b
def total : Nat := sum (cons one (cons two nil))
def flip : Bit -> Bit := fun (b : Bit) => pick Bit b no yes
def twice : (Bit -> Bit) -> Bit -> Bit := fun (f : Bit -> Bit) (b : Bit) => f (f b)
'''
# Shared higher-order arguments apply flip 32768 times. With wh_start
# bypassed the ordinary comparison exhausts the default checker budget.
BIG = 'twice (' * 15 + 'flip' + ')' * 15 + ' yes'
GOOD = f'''theorem forward : Holds folded by term decide
theorem backward (P : Bit -> Prop) (h : P folded) : P yes by term h
theorem indexCase : Holds indexed by term decide
theorem opaqueCase : Holds (keep truth folded) by term decide
theorem fields : EqNat total three by term eqNat_refl three
theorem openCase (b : Bit) : Holds (pick Bit yes yes b) by term decide
def big : Bit := {BIG}
theorem checkBig : Holds big by term decide
'''
BAD = {
    'WrongHead': ': Holds (flip folded) by term decide',
    'Reverse': '(P : Bit -> Prop) (h : P (flip folded)) : P yes by term h',
    'Index': ': Holds (flip indexed) by term decide',
    'Fields': ': EqNat total two by term eqNat_refl two',
    'Open': '(b : Bit) : Holds (pick Bit yes b yes) by term decide',
    'Opaque': ': Holds (keep truth (flip folded)) by term decide',
}

# These proofs now have symbolic implementations in the library. Also run
# the original computations: sharing delayed *arguments* in the head machine
# alone can repeat the same applications until the declaration runs out of
# fuel. This is not a request to evaluate a value outside the kernel.
REPLAY = '''import RamReplayMissQ
theorem replayFresh : Holds (rfrChk rfr213) := decide
theorem replayMiss : Holds (rqChk rfr213) := decide
theorem replayPast : Holds (notB (rfrChk (succ rfr213))) := decide
'''


def main(checker):
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copy(ROOT / 'FormLang/Native.form', tmp)
        for name, body in [('Positive', GOOD), *BAD.items()]:
            path = Path(tmp) / f'{name}.form'
            reject = name in BAD
            path.write_text(BASE + ('theorem rejected ' + body + '\n' if reject else body))
            result = subprocess.run([checker, '--check', path.name], cwd=tmp, env={'PATH': ''},
                                    text=True, capture_output=True, timeout=30)
            if reject:
                expected = f'{path.name}:{len(BASE.splitlines()) + 1}: declaration rejected failed type checking'
                ok = result.returncode == 1 and result.stderr.strip() == expected
            else:
                ok = (result.returncode == 0 and not result.stderr and
                      'checked checkBig by term' in result.stdout.splitlines())
            if not ok:
                raise SystemExit(f'{name}: unexpected exit {result.returncode}\n{result.stdout[-300:]}{result.stderr}')
        for source in (ROOT / 'FormLang').glob('*.form'):
            shutil.copyfile(source, Path(tmp) / source.name)
        (Path(tmp) / 'Replay.form').write_text(REPLAY)
        result = subprocess.run([checker, '--check', 'Replay.form'], cwd=tmp, env={'PATH': ''},
                                text=True, capture_output=True, timeout=180)
        if (result.returncode or result.stderr or
                any(f'checked {goal} by term' not in result.stdout.splitlines()
                    for goal in ('replayFresh', 'replayMiss', 'replayPast'))):
            raise SystemExit(f'replay: unexpected exit {result.returncode}\n{result.stdout[-300:]}{result.stderr}')
    print('PASS: closed head conversion, shared application fallback, replay and mismatch controls')


if __name__ == '__main__':
    main(Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / 'form').resolve())
