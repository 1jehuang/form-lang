#!/usr/bin/env python3
"""Marshal JSON data into Form and check the exact bytes returned by --eval."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FORM = ROOT / 'form'
MODULES = ('Native', 'TsoModel', 'BinNat', 'NatDivMod', 'NatLin', 'PList',
           'MermaidText', 'MermaidId', 'MermaidGraph', 'Mermaid', 'MermaidProof')
SHAPES = {'box': 'mdBox', 'round': 'mdRound', 'diamond': 'mdDiamond'}
DIRECTIONS = {'LR': 'mdLR', 'RL': 'mdRL', 'TB': 'mdTB', 'BT': 'mdBT', 'TD': 'mdTB'}
# These are exactly the inhabitants of MDLetter and MDDigit, with a single
# space between words. No caller-provided string is interpolated as Form.
WORD = r'[a-zA-Z0-9!()+,./=?-]+'
LABEL = re.compile(rf'{WORD}(?: {WORD})*')
SOURCE_LIMIT = 131072  # per module in the checked-in Form host


def fields(obj, allowed, where):
    if not isinstance(obj, dict) or obj.keys() - allowed:
        raise ValueError(f'{where}: expected an object with fields {sorted(allowed)}')


def choice(value, names, where):
    if not isinstance(value, str) or value not in names:
        raise ValueError(f'{where}: expected one of {", ".join(names)}')
    return names[value]


def seq(kind, terms):
    terms = list(terms)
    return ''.join(f'(consL {kind} {item} ' for item in terms) + f'(nilL {kind})' + ')' * len(terms)


def ink(c):
    name = 'mdDigit' if c.isdigit() else 'mdLetter'
    return f'({name} c{ord(c)})'


def word(text):
    return f'(mdWord {ink(text[0])} {seq("MDInk", map(ink, text[1:]))})'


def label(text, where):
    if not isinstance(text, str) or not LABEL.fullmatch(text):
        raise ValueError(f'{where}: use nonempty ASCII words ({WORD}) separated by one space')
    first, *rest = text.split(' ')
    return f'(mdLabel {word(first)} {seq("MDWord", map(word, rest))})'


def node(i, obj):
    fields(obj, {'shape', 'label'}, f'nodes[{i}]')
    shape = choice(obj.get('shape', 'box'), SHAPES, f'nodes[{i}].shape')
    title = label(obj.get('label'), f'nodes[{i}].label')
    return f'(mdNode {shape} {title})'


def index(value, where):
    # Limit expansion to unary Nat, not the graph's vertex range. Quote
    # digits least-significant first, just like Form's own mdDigits.
    if type(value) is not int or not 0 <= value <= 4095:
        raise ValueError(f'{where}: expected an integer from 0 to 4095')
    digits = seq('MDDigit', (f'c{ord(c)}' for c in reversed(str(value))))
    return f'(mdNumber {digits})'


def edge(i, obj):
    fields(obj, {'from', 'to', 'label'}, f'edges[{i}]')
    src = index(obj.get('from'), f'edges[{i}].from')
    dst = index(obj.get('to'), f'edges[{i}].to')
    caption = '(none MDLabel)'
    if 'label' in obj:
        text = label(obj['label'], f'edges[{i}].label')
        caption = f'(some MDLabel {text})'
    return f'(mdEdge {src} {dst} {caption})'


def module(graph):
    fields(graph, {'direction', 'nodes', 'edges'}, 'graph')
    d = choice(graph.get('direction', 'TB'), DIRECTIONS, 'direction')
    ns, es = graph.get('nodes'), graph.get('edges', [])
    if not isinstance(ns, list) or not isinstance(es, list):
        raise ValueError('nodes and edges must be arrays')
    nodes = seq('MDNode', (node(i, v) for i, v in enumerate(ns)))
    edges = seq('MDEdge', (edge(i, e) for i, e in enumerate(es)))
    return f'''import MermaidProof
def inputDir : MDDir := {d}
def inputNodes : MDNodes := {nodes}
def inputEdges : MDEdges := {edges}
def result : Option MDText := mdGenerate inputDir inputNodes inputEdges
'''


def byte_term(c):
    if c in '\n ">[]{}|':
        return f'c{ord(c)}'
    if not LABEL.fullmatch(c):
        raise ValueError('unexpected character in Form readback')
    return f'(mdPrint {ink(c)})'


def readback(raw):
    if raw == '(none (List MDByte))\n':
        raise ValueError('Form rejected the graph: require a node and valid zero-based edge endpoints')
    text = ''.join(chr(int(n)) for n in re.findall(r'\bc([0-9]{1,3})\b', raw))
    terms = seq('MDByte', map(byte_term, text))
    if not text or raw != f'(some (List MDByte) {terms})\n':
        raise ValueError('malformed Form readback')
    return text


def witness(text):
    # Share repeated byte constructors and name tails to stay within the
    # parser's depth limit. Check one equality for the entire literal.
    lines = ['import Diagram']
    for c in sorted(set(text)):
        lines.append(f'def put{ord(c)} : MDText -> MDText := consL MDByte {byte_term(c)}')
    tail = '(nilL MDByte)'
    for start in reversed(range(0, len(text), 512)):
        block = text[start:start + 512]
        prefix = ''.join(f'(put{ord(c)} ' for c in block)
        body = prefix + tail + ')' * len(block)
        tail = f'bytes{start}'
        lines.append(f'def {tail} : MDText := {body}')
    return '\n'.join(lines) + f'''
def candidate : MDText := {tail}
theorem emitted : MDFlowchart inputDir inputNodes inputEdges candidate :=
  mp (Eq (Option MDText) result (some MDText candidate))
    (MDFlowchart inputDir inputNodes inputEdges candidate)
    (md_generate_iff inputDir inputNodes inputEdges candidate) (eq_refl (some MDText candidate))
'''


def run_form(directory, name, source, evaluate=None):
    if len(source) > SOURCE_LIMIT:
        raise ValueError(f'{name}: exceeds the Form source budget')
    (directory / name).write_text(source, encoding='ascii')
    args = ['--check', name] if evaluate is None else ['--eval', name, evaluate]
    proc = subprocess.run([FORM, *args], cwd=directory, capture_output=True, text=True, timeout=60)
    if proc.returncode:
        raise ValueError(f'{name}: {proc.stderr.strip() or "Form failed"}')
    return proc.stdout


def generate(graph):
    source = module(graph)
    digest = sha256(FORM.read_bytes()).hexdigest()
    if (ROOT / 'bootstrap/form.sha256').read_bytes() != f'{digest}  form\n'.encode():
        raise ValueError('form differs from bootstrap/form.sha256')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        for name in MODULES:
            shutil.copyfile(ROOT / 'FormLang' / f'{name}.form', work / f'{name}.form')
        text = readback(run_form(work, 'Diagram.form', source, evaluate='result'))
        receipt = run_form(work, 'Output.form', witness(text))
        if 'checked emitted by term' not in receipt.splitlines():
            raise ValueError('missing proof for proposed bytes')
        return text


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate JSON key')
    return obj


def main():
    parser = argparse.ArgumentParser(description='Write a Form-checked Mermaid flowchart to stdout.')
    parser.add_argument('graph', nargs='?', default='-', help='JSON graph file or - for stdin (default)')
    args = parser.parse_args()
    try:
        if args.graph == '-':
            data = sys.stdin.buffer.read(SOURCE_LIMIT + 1)
        else:
            with open(args.graph, 'rb') as graph:
                data = graph.read(SOURCE_LIMIT + 1)
        if len(data) > SOURCE_LIMIT:
            raise ValueError('input exceeds 128 KiB')
        text = generate(json.loads(data, object_pairs_hook=unique))
    except (OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as exc:
        parser.error(str(exc))
    sys.stdout.buffer.write(text.encode('ascii'))


if __name__ == '__main__':
    main()
