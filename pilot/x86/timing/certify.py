"""Translate the exact saved medians and predictions into a kernel-checked claim."""
import json
import tempfile
import subprocess
from profile import HERE, read
from pathlib import Path

p = json.loads((HERE/'profile.json').read_text())['predictions']
rows = [(p[f'{n}:{o}'],t) for i in (1,2,3) for (n,o),t in read(HERE/'results'/f'test{i}.txt').items()]
# Include all three candidates in each proof row; Lean recomputes absolute errors.
source = '''import FormLang.Experiments.TimingError
open FormLang.Experiments.TimingError
structure Row where
  base : Int
  leaf : Int
  aligned : Int
  actual : Int
'''
source += 'def rows : List Row := [' + ','.join('⟨%d,%d,%d,%d⟩'%(*v,t) for v,t in rows) + ']\n'
source += '''def loss (f : Row → Int) := (rows.map fun r => (f r - r.actual).natAbs).sum
example : loss Row.aligned < loss Row.leaf ∧ loss Row.aligned < loss Row.base := by decide
example : rows.length = 96 := by decide
def samples : List Sample := rows.map fun r => ⟨⟨r.aligned-346,r.aligned+346⟩,r.actual⟩
example : ∀ s ∈ samples, s.prediction.Contains s.observedPs :=
  (checkBounds_iff samples).mp (by decide)
'''
with tempfile.TemporaryDirectory() as d:
    file = Path(d)/'Check.lean'
    file.write_text(source)
    subprocess.run(['lake','env','lean',str(file)],cwd=HERE.parents[2],check=True)
