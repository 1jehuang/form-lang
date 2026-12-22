#!/usr/bin/env python3
"""Reject stale diagram evidence in isolated copies of the real proof roots."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
# Root, implementation or witness, unchanged proof, unique edit.
CASES = (
    ('DiagramRender', 'DiagramSvg', 'd_svg_bytes',
     b'dsWriteSvg g (dPlan w h bs ws)', b'dsWriteSvg g (dPlan (succ w) h bs ws)'),
    ('DiagramRender', 'DiagramIntent', 'd_price_exact',
     b'fun (xs : DText) => dPut shared', b'fun (xs : DText) => dPut zero'),
    ('DiagramRender', 'DiagramFused', 'dpf_parallel',
     b'dqsLt a d', b'leb a d'),
    ('DiagramRender', 'DiagramFused', 'dpf_fusion',
     b'dpfRow A event w later events', b'dpfRow A event w (consL dqsTrack w later) events'),
    ('DiagramRender', 'DiagramIntent', 'd_price_previous',
     b'dCharge g p ink', b'dCharge g p zero'),
    ('DiagramRender', 'DiagramProblem', 'd_legible_eq',
     b'andB (dEarlyStems p) (andB (dValid g p)', b'andB yes (andB (dValid g p)'),
    ('DiagramRender', 'DiagramEarly', 'd_early_stems',
     b'xs (dcvLegs xs)', b'xs (nilL dcvLeg)'),
    ('DiagramPairWork', 'DiagramPairWork', 'd_price_work',
     b'(dpfEvent s t a) (succ n))\n', b'(dpfEvent s t a) n)\n'),
    ('DiagramPairWork', 'DiagramPairWork', 'dpc_compare',
     b'mul (length dqsLeg v) (length dqsLeg w)', b'mul (length dqsLeg v) (length dqsLeg v)'),
    ('DiagramRender', 'DiagramGrid', 'dgr_offset_mul',
     b'pick Nat (isZero count) zero', b'pick Nat (isZero count) one'),
    ('DiagramOffset', 'DiagramGrid', 'dgr_one_row_mul',
     b'dgrOffset (dgrTwice (dPitch b)) j', b'dgrOffset (dPitch b) j'),
    ('DiagramDecimalFast', 'DiagramDecimalFast', 'ds_dec_run',
     b'go (natDiv n dn10) (put a (natMod n dn10))', b'go (natDiv n dn9) (put a (natMod n dn10))'),
    ('DiagramDecimalFast', 'DiagramDecimalFast', 'ds_dec_fast',
     b'(put a zero) (dsDecRun', b'(put a one) (dsDecRun'),
    ('DiagramDecimalFast', 'DiagramDecimalFast', 'ds_dec_digits',
     b': DText := dPut (add dn48 d)', b': DText := dPut (add dn49 d)'),
    ('DiagramDecimalFast', 'DiagramDecimalFast', 'ds_dec_ticks',
     b'dsDecTick (i d : Nat) : Nat := succ i', b'dsDecTick (i d : Nat) : Nat := i'),
    ('DiagramExtraction', 'DiagramExtraction', 'dex_range',
     b'go (dPut i xs)', b'go (dPut (succ i) xs)'),
    ('DiagramExtraction', 'DiagramExtraction', 'dex_member',
     b': Bit := elem Nat beq i xs', b': Bit := elem Nat beq (succ i) xs'),
    ('DiagramRetryFloor', 'DiagramRetryFloor', 'drf_lex',
     b'dPut dn99 (dPut zero', b'dPut dn100 (dPut zero'),
    ('DiagramBuildRivals', 'DiagramBuildRivals', 'dbrBoundary',
     b'dbrLine dn34 dn48 dn79', b'dbrLine dn35 dn48 dn79'),
    ('DiagramShortcutTests', 'DiagramShortcutTests', 'd_shortcut_legible',
     b'box dn23 dn42', b'box dn22 dn42'),
    ('DiagramBuildSample', 'DiagramBankMeasure', 'dkq_measure',
     b'add dn120 (add dn120 dn94)', b'add dn120 (add dn120 dn95)'),
    ('DiagramBuildSample', 'DiagramBankMeasure', 'dkq_measure',
     b'add dn120 dn114', b'add dn120 dn115'),
    # Keep a normal, type-correct router but delay its split. The score
    # certificate must reject the new production result, not the rival.
    ('DiagramBuildSample', 'DiagramPleat', 'd_build_score',
     b'let bend := add (dBottom s) two', b'let bend := add (dBottom s) three'),
    ('DiagramMinimax', 'DiagramOracle', 'dqa_ask_node',
     b'dqMeter A ok score (fun (n : Nat) => n) succ',
     b'dqMeter A ok score (fun (n : Nat) => n) (fun (n : Nat) => n)'),
)


def stage(directory, module):
    path = directory / f'{module}.form'
    if path.exists():
        return
    data = (ROOT/'FormLang'/path.name).read_bytes()
    path.write_bytes(data)
    for line in data.splitlines():
        match = re.fullmatch(rb'import\s+([A-Za-z_]\w*)', line.partition(b'#')[0].strip())
        if match:
            stage(directory, match[1].decode())


def reject(directory, root, proof, *inputs):
    mode = '--filter' if inputs else '--check'
    result = subprocess.run([ROOT/'form', mode, f'{root}.form', *inputs],
                            cwd=directory, env={'PATH': ''}, capture_output=True, timeout=300)
    expected = f'declaration {proof} failed type checking\n'.encode()
    if result.returncode != 1 or result.stderr != expected or (inputs and result.stdout):
        raise SystemExit(f'{root} {mode}: expected rejection at {proof}, got exit {result.returncode}, '
                         f'{len(result.stdout)} stdout bytes, stderr {result.stderr!r}')
    print(f'PASS: {root} {mode} rejected at {proof}')


def main():
    for root, module, proof, before, after in CASES:
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR') or None) as tmp:
            directory = Path(tmp)
            stage(directory, root)
            path = directory / f'{module}.form'
            data = path.read_bytes()
            if data.count(before) != 1:
                raise SystemExit(f'{module}: expected exactly one occurrence of {before!r}')
            path.write_bytes(data.replace(before, after))
            print(f'{module}: {before!r} -> {after!r}')
            reject(directory, root, proof)
            if root == 'DiagramRender':
                reject(directory, root, proof, ROOT/'examples/mermaid/tiny.mmd')


if __name__ == '__main__':
    main()
