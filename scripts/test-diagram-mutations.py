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
    ('DiagramIntern', 'DiagramIntern', 'dex_find',
     b'i (go (succ i))', b'i (go (succ (succ i)))'),
    ('DiagramIntern', 'DiagramIntern', 'dex_head',
     b'explicit (dexUpdate node xs i) xs', b'explicit xs xs'),
    ('DiagramPitch', 'DiagramPitch', 'dex_observe',
     b'pick DBand (dNull Nat tail)', b'pick DBand yes'),
    ('DiagramPitch', 'DiagramPitch', 'dex_observe',
     b'(add zero (natMax (dX sz) zero))', b'(add one (natMax (dX sz) zero))'),
    ('DiagramBusy', 'DiagramBusy', 'dex_busy_scan',
     b'orB (hit e l) (go ls)', b'orB (hit e l) no'),
    ('DiagramBusy', 'DiagramBusy', 'dex_busy',
     b'(beq (dTarget e) id))) (dEdges g)', b'(beq (dSource e) id))) (dEdges g)'),
    ('DiagramDense', 'DiagramDense', 'dd_adjacent',
     b':= orB (beq t zero) (beq t n)', b':= orB (beq t zero) (leb t n)'),
    ('DiagramDense', 'DiagramDense', 'dd_get',
     b'andB b (ddLink n t)', b'andB yes (ddLink n t)'),
    ('DiagramChatSample', 'DiagramChatBytes', 'd_chat_parse',
     b'dn115 dn107 dn32 dn74 dn99 dn111 dn100 dn101', b'dn115 dn107 dn32 dn75 dn99 dn111 dn100 dn101'),
    ('DiagramChatSample', 'DiagramChatBytes', 'd_chat_svg',
     b'(dPut dn103 (dPut dn62 (dPut dn10 dEmpty)', b'(dPut dn103 (dPut dn62 (dPut dn13 dEmpty)'),
    ('DiagramChatSample', 'DiagramChatSample', 'd_chat_replay',
     b'dchPlan6 dn0 dn0 dchPlan6 dchPlan12 dchPlans13', b'dchPlan6 dn0 dn1 dchPlan6 dchPlan12 dchPlans13'),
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


def witnesses(source, svg):
    """Quote the files with just Nat and List constructors, never SVG helpers."""
    yield 'import DiagramChatBytes'
    yield 'def fC : Nat -> List Nat -> List Nat := consL Nat'
    yield 'def fb0 : Nat := zero'
    for i in range(1, 256):
        yield f'def fb{i} : Nat := succ fb{i-1}'
    for name, fixture in [('Source', source), ('Output', svg)]:
        remaining = fixture.read_bytes()
        tail = '(nilL Nat)'
        while remaining:
            remaining, chunk = remaining[:-64], remaining[-64:]
            body = ''.join(f'(fC fb{b} ' for b in chunk) + tail + ')' * len(chunk)
            tail = f'file{name}{len(remaining)}'
            yield f'def {tail} : List Nat := {body}'
        yield f'theorem file{name} : Eq (List Nat) dChat{name} {tail} := @eq_refl (List Nat) {tail}'


def check_chat_files():
    # Check that the compressed Form literals denote the external files.
    # A change to either .mmd or .svg must fail even when no .form file moved.
    fixtures = ROOT/'examples/mermaid'
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR') or None) as tmp:
        directory = Path(tmp)
        stage(directory, 'DiagramChatBytes')
        lines = witnesses(fixtures/'chat.mmd', fixtures/'chat.svg')
        proof = directory/'ChatFiles.form'
        proof.write_text('\n'.join(lines) + '\n', encoding='ascii')
        result = subprocess.run([ROOT/'form', '--check', proof.name], cwd=directory, env={'PATH': ''},
                                capture_output=True, text=True, timeout=30)
        verdicts = set(result.stdout.splitlines())
        if (result.returncode or result.stderr or ' axioms:' in result.stdout or
                not {'checked fileSource by term', 'checked fileOutput by term'} <= verdicts):
            raise SystemExit('checking chat fixture bytes: ' + result.stderr)
        print('PASS: chat.mmd and chat.svg match the checked Form byte lists')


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
    check_chat_files()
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
