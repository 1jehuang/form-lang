#!/usr/bin/env python3
"""Check Form ports of non-Architecture Lean leaves (Hardware, Machine,
Experiments) and kill one implementation mutant per gate, using the same
runner as check-architecture.py."""
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    'check_architecture', Path(__file__).resolve().parent / 'check-architecture.py')
arch = importlib.util.module_from_spec(spec)
spec.loader.exec_module(arch)

GATES = [
    ('HwIntegerControl',
     ['add64', 'taken', 'nextRip', 'branch_targets', 'add64_below', 'ex_carry_val',
      'ex_carry_flags', 'ex_overflow_val', 'ex_overflow_flags', 'ex_less', 'ex_small_flags'],
     # OF forgets that the result sign must differ from the operand sign.
     '(andB (beqB (sign x) (sign y)) (bne (sign (lowK icN64 (nadd x y))) (sign x)))',
     '(beqB (sign x) (sign y))',
     'ex_small_flags'),
]

if __name__ == '__main__':
    arch.run_gates(GATES)
