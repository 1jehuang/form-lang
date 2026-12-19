"""Compare checked assumption proof frames with explicit witnesses."""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('compiler', nargs='?', type=Path, default=ROOT / 'form')
    compiler = args.parse_args().compiler.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'Proof.form'
        out = Path(tmp) / 'frame'
        (src.parent / 'Logic.form').write_bytes((ROOT / 'scripts/kernel/Logic.form').read_bytes())

        def frame(body, error=None):
            header = 'import Logic\n' if '/\\' in body else ''
            src.write_text(f'{header}theorem keep {body}\n')
            result = subprocess.run([compiler, '--proof-frame', src, out],
                                    capture_output=True, text=True, timeout=10)
            if error:
                assert result.returncode == 1 and error in result.stderr, (body, result)
                assert not out.exists(), body
                return
            assert result.returncode == 0, (body, result)
            data = out.read_bytes()
            out.unlink()
            assert data, body
            return data

        def witness(prefix, name):
            assert frame(prefix + ' assumption') == frame(prefix + ' exact ' + name), prefix

        pq = '(P Q : Prop) '
        witness(pq + '(h : P) : P := by', 'h')
        witness(pq + '(h k : P) (q : Q) : P := by', 'k')
        witness(pq + '(earlierProof : ((P -> Q))) (q : Q) : P -> Q := by', 'earlierProof')
        witness(pq + r'(h : P /\ Q) (q : Q) : P /\ Q := by', 'h')
        witness(pq + ': P -> Q -> P := by intro x y;', 'x')
        witness(pq + ': (P -> Q) -> Q -> P -> Q := by intro f q;', 'f')
        witness(': forall (A B : Prop) (x : A) (y : B), A := by intro A B x y;', 'x')
        witness(pq + '(h : P) : Q -> P := by intro (q : Q);', 'h')
        witness(pq + '(f : P -> Q) : P -> Q := by intro x; apply f;', 'x')
        witness(pq + '(f : P -> Q) : P -> Q := by intro (x : P); apply f; '
                'let y : P := x; have h : P := y;', 'h')
        shadow = '(q : Q) : P := by have h : Q := q;'
        witness(pq + '(k h : P) ' + shadow, 'k')
        dependent = '(A : Type) (P : A -> Prop) (x y : A) (f : forall (a : A), P a) '
        rebound = ': P x := by have x : A := y; have later : P x := f x;'
        witness(dependent + '(h : P x) ' + rebound, 'h')

        script = 'invalid or excessive structured proof script'
        # Repeatedly stripping nested outer pairs consumes the scan budget.
        def nested(n):
            return pq + '(h : ' + '(' * n + 'P' + ')' * n + ') (q : Q) : P := by'

        witness(nested(128), 'h')
        frame(nested(256) + ' assumption', script)
        frame(dependent + rebound + ' assumption', script)
        frame(pq + '(h : P) ' + shadow + ' assumption', script)
        frame(pq + '(h : P) (P : Prop) : P := by assumption', script)
        frame(pq + '(h : P -> Q) : Q -> P := by assumption', script)
        frame(pq + '(h : P) : P := by assumption; exact h', script)
        frame(pq + '(h : P) : Q := by have q : Q := h; assumption', 'keep failed type checking')
        frame(pq + ': P -> Q := by intro (x : Q); assumption', 'keep failed type checking')
    print('Form assumption: checked witness frames, scope and rejection cases passed')


if __name__ == '__main__':
    main()
