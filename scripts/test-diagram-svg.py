#!/usr/bin/env python3
"""Run the real byte filter, or inspect four existing SVGs in a directory."""
from itertools import combinations
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple
import xml.etree.ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
# Transcribed from the four .mmd inputs, in source order. All edges are solid -->.
CASES = {
    'tiny': ('TB', [('rect', 'A'), ('rect', 'B')], [(0, 1, '')]),
    'retry': ('LR', [('round', 'Start'), ('diamond', 'Ready?'), ('rect', 'Retry'),
                     ('round', 'Done')],
              [(0, 1, ''), (1, 3, 'Yes'), (1, 2, 'No'), (2, 1, '')]),
    'build': ('TB', [('round', 'Build'), ('rect', 'Lint'), ('rect', 'Test'),
                     ('rect', 'Review'), ('diamond', 'All pass?'), ('rect', 'Fix'),
                     ('round', 'Ship')],
              [(0, 1, ''), (0, 2, ''), (0, 3, ''), (1, 4, ''), (2, 4, ''),
               (3, 4, ''), (4, 6, 'Yes'), (4, 5, 'No'), (5, 0, '')]),
    'labels': ('LR', [('circle', 'Input'), ('rect', 'Select')],
               [(0, 1, 'Go'), (0, 1, 'Again'), (1, 1, 'Retry'), (1, 0, 'Back')]),
}

# (overlaps, proper crossings, changes of heading, length, width + height)
# Measured fixture regressions, not a claim about arbitrary drawings. A
# shorter shared run does not alter the count in the objective.
BASELINES = {'tiny': (0, 0, 0, 16, 96), 'retry': (0, 0, 5, 188, 208),
             'build': (1, 0, 11, 524, 262), 'labels': (0, 0, 7, 255, 160)}

NS = '{http://www.w3.org/2000/svg}'
PAINT = ' fill stroke stroke-linejoin stroke-width'
ATTRS = {
    'svg': 'width height viewBox role font-family font-size font-weight fill',
    'defs': '', 'marker': 'id markerUnits markerWidth markerHeight viewBox refX refY orient',
    'path': 'd fill', 'g': 'data-edge data-from data-to data-label data-node fill font-weight',
    'polyline': 'points marker-end' + PAINT, 'polygon': 'points' + PAINT,
    'rect': 'x y width height rx' + PAINT, 'circle': 'cx cy r' + PAINT,
    'text': ('x y textLength lengthAdjust text-anchor dominant-baseline '
             '{http://www.w3.org/XML/1998/namespace}space'),
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def children(parent, *tags):
    check([e.tag for e in parent] == list(tags), f'unexpected contents of {parent.tag} {parent.attrib}')
    return parent


def metadata(g):
    return {k: v for k, v in g.attrib.items() if k.startswith('data-')}


def points(e):
    pts = [tuple(map(int, p.split(','))) for p in e.attrib['points'].split()]
    check(len(pts) >= 2 and all(len(p) == 2 for p in pts), 'invalid points')
    return pts


class Box(NamedTuple):
    left: int
    top: int
    right: int
    bottom: int
    inset_x: float = 0
    inset_y: float = 0

    @property
    def center(self):
        return (self.left + self.right) / 2, (self.top + self.bottom) / 2

    def contains(self, x, y):
        return self.left <= x <= self.right and self.top <= y <= self.bottom

    def overlaps(self, b):
        # Strict comparisons also detect a segment through an open box, or a proper crossing.
        return (self.left < b.right and b.left < self.right and
                self.top < b.bottom and b.top < self.bottom)

    def shared(self, b):
        if self.top == self.bottom == b.top == b.bottom:
            return max(0, min(self.right, b.right) - max(self.left, b.left))
        if self.left == self.right == b.left == b.right:
            return max(0, min(self.bottom, b.bottom) - max(self.top, b.top))
        return 0

    def port(self, p, neighbor):
        # Straight sides admit offset ports. Circles and diamonds require the four extrema.
        x, y = p
        u, v = neighbor
        if x == u:
            return (self.left + self.inset_x <= x <= self.right - self.inset_x and
                    (v < y == self.top or v > y == self.bottom))
        return (self.top + self.inset_y <= y <= self.bottom - self.inset_y and
                (u < x == self.left or u > x == self.right))


def panel(root, g, key, index, kind, caption):
    check(metadata(g) == {key: str(index)}, f'wrong {key} order at {index}')
    s, t = children(g, {'round': 'rect', 'diamond': 'polygon'}.get(kind, kind), 'text')
    a = s.attrib
    if kind == 'circle':
        x, y, r = int(a['cx']), int(a['cy']), int(a['r'])
        box = Box(x-r, y-r, x+r, y+r, r, r)
    elif kind == 'diamond':
        top, right, bottom, left = points(s)
        x, y = top[0], right[1]
        box = Box(left[0], top[1], right[0], bottom[1], right[0]-x, bottom[1]-y)
        check(bottom[0] == x and left[1] == y and box.center == (x, y), 'not a diamond')
    else:
        x, y, w, h = (int(a[k]) for k in ('x', 'y', 'width', 'height'))
        r = float(s.get('rx', '0'))
        check(0 <= 2*r <= min(w, h) and (r > 0) == (kind == 'round'), f'corners of {caption}')
        box = Box(x, y, x+w, y+h, max(1, r), max(1, r))
    check(t.text == caption and t.get('text-anchor') == 'middle' and
          t.get('dominant-baseline') == 'central' and
          (int(t.attrib['x']), int(t.attrib['y'])) == box.center, f'missing or displaced {caption!r}')
    check(0 < float(t.attrib['textLength']) < box.right - box.left and
          0 < float(root.attrib['font-size']) < box.bottom - box.top, f'text does not fit: {caption}')
    check(a['fill'] != 'none' and g.get('fill', root.attrib['fill']) not in ('none', a['fill']) and
          a['stroke'] != 'none' and float(a['stroke-width']) > 0, f'invisible {caption}')
    return box


def inspect(name, root, regression=False):
    direction, vertices, edges = CASES[name]
    captions = {i: c for i, (_, _, c) in enumerate(edges) if c}
    check(root.tag == 'svg' and root.get('role') == 'img', 'expected SVG image')
    x, y, w, h = map(int, root.attrib['viewBox'].split())
    width, height = int(root.attrib['width']), int(root.attrib['height'])
    check(x == y == 0 and min(w, h) > 0 and (width, height) == (4*w, 4*h), 'bad dimensions')
    canvas = Box(0, 0, w, h)
    n = len(edges) + len(captions) + len(vertices)
    defs, bg, *groups = children(root, 'defs', 'rect', *(['g'] * n))
    marker, = children(defs, 'marker')
    path, = children(marker, 'path')
    check(path.get('d') and path.attrib['fill'] != 'none' and
          min(float(marker.attrib[k]) for k in ('markerWidth', 'markerHeight')) > 0 and
          marker.get('orient') in ('auto', 'auto-start-reverse') and
          re.fullmatch(r'[\w-]+', marker.attrib['id']), 'invalid arrowhead')
    check(bg.get('width') == bg.get('height') == '100%', 'missing background')
    groups = iter(groups)
    routes = []
    for i, (src, dst, _) in enumerate(edges):
        g = next(groups)
        check(metadata(g) == {'data-edge': str(i), 'data-from': str(src), 'data-to': str(dst)},
              f'edge {i} metadata')
        line, = children(g, 'polyline')
        check(line.get('fill') == 'none' and line.attrib['stroke'] not in ('none', bg.attrib['fill']) and
              float(line.attrib['stroke-width']) > 0 and
              line.get('marker-end') == f"url(#{marker.attrib['id']})", f'edge {i} style')
        routes.append(points(line))

    labels = {i: panel(root, next(groups), 'data-label', i, 'round', c) for i, c in captions.items()}
    nodes = [panel(root, next(groups), 'data-node', i, k, c) for i, (k, c) in enumerate(vertices)]
    axis = 0 if direction == 'LR' else 1
    check(nodes[0].center[axis] < nodes[1].center[axis], f'wrong flow direction {direction}')
    boxes = nodes + list(labels.values())
    for b in boxes:
        check(canvas.contains(b.left, b.top) and canvas.contains(b.right, b.bottom), 'clipped box')
    check(all(a.right < b.left or b.right < a.left or a.bottom < b.top or b.bottom < a.top
              for a, b in combinations(boxes, 2)), 'overlapping or touching boxes')

    segments = []
    turns = distance = 0
    for i, route in enumerate(routes):
        src, dst, _ = edges[i]
        check(nodes[src].port(route[0], route[1]) and nodes[dst].port(route[-1], route[-2]),
              f'edge {i} ports')
        check(all(canvas.contains(*p) for p in route), f'edge {i} out of bounds')
        obstacles = nodes + [b for j, b in labels.items() if j != i]
        last = None
        for (x, y), (u, v) in zip(route, route[1:]):
            check((x == u) != (y == v), f'edge {i} diagonal or empty segment')
            heading = ((u > x) - (u < x), (v > y) - (v < y))
            turns += last is not None and last != heading
            last = heading
            distance += abs(x - u) + abs(y - v)
            s = Box(min(x, u), min(y, v), max(x, u), max(y, v))
            check(not any(s.overlaps(b) for b in obstacles), f'edge {i} through box')
            segments.append((i, s))
        if i in labels:
            check(any(j == i and s.contains(*labels[i].center) for j, s in segments),
                  f'label off edge {i}')

    # Diagnostics only: one count per distinct-edge segment pair, never a point contact.
    pairs = [(a, b) for (i, a), (j, b) in combinations(segments, 2) if i != j]
    crossings = sum(a.overlaps(b) for a, b in pairs)
    shared = [a.shared(b) for a, b in pairs]
    score = (sum(n > 0 for n in shared), crossings, turns, distance, w + h)
    if regression:
        check(score <= BASELINES[name], f'{name} layout regression: {score} vs {BASELINES[name]}')
        if score[:2] == BASELINES[name][:2]:
            check(sum(shared) <= (2 if name == 'build' else 0), f'{name} shared stem grew')
    return (f'viewBox={w}x{h} nodes={len(nodes)} arrows={len(edges)} labels={len(labels)} '
            f'proper_crossings={crossings} shared_runs={score[0]} shared_units={sum(shared)} '
            f'score={score}')


def load(file):
    data = file.read_bytes()
    check(b'<!DOCTYPE' not in data and b'<?xml-stylesheet' not in data, 'non-static XML')
    root = ET.fromstring(data)
    for e in root.iter():
        check(e.tag.startswith(NS), f'not SVG: {e.tag}')
        e.tag = e.tag[len(NS):]
        check(e.tag in ATTRS and e.attrib.keys() <= set(ATTRS[e.tag].split()),
              f'unexpected element/attribute: {e.tag} {e.attrib}')
        check(not len(e) or e.tag in ('svg', 'defs', 'marker', 'g'), 'nested graphic')
        check((e.tag == 'text' or not (e.text or '').strip()) and not (e.tail or '').strip(), 'stray text')
        for k in ('stroke', 'fill'):
            check(re.fullmatch(r'none|#[\da-fA-F]{3}(?:[\da-fA-F]{3})?', e.get(k, 'none')), 'non-static paint')
    return root


def inspect_directory(directory, regression=False):
    for name in CASES:
        file = directory / (name + '.svg')
        try:
            root = load(file)
            print(f'{name}: {inspect(name, root, regression)}')
            # Rejection controls on the actual XML, without touching the files.
            if name == 'tiny':
                del root[-1]
            elif name == 'retry':
                text = root.find('g[@data-label]/text')
                text.set('x', str(int(text.get('x')) + 1))
            else:
                continue
            try:
                inspect(name, root)
            except ValueError:
                continue
            sys.exit(f'{file}: accepted damaged SVG')
        except (ValueError, KeyError, OSError, ET.ParseError) as exc:
            sys.exit(f'{file}: {exc}')


def run_filter(directory):
    def render(path, reject=False):
        result = subprocess.run([ROOT/'form', '--filter', ROOT/'FormLang/DiagramRender.form', path],
                                env={'PATH': ''}, cwd=directory, capture_output=True, timeout=300)
        if reject:
            check(result.returncode == 1 and result.stderr == b'filter rejected input\n' and
                  not result.stdout, f'not a clean parse rejection: {path.read_bytes()!r} {result.stderr!r}')
        else:
            check(result.returncode == 0 and not result.stderr and result.stdout.isascii(),
                  f'{path}: {result.stderr!r}')
        return result.stdout

    # --eval is a regression cross-check, not how the renderer gets its
    # input or evidence. Compare the entire constructor spelling, including
    # the final newline of each tracked file. Do not accept a name prefix.
    def literal(name):
        raw = (ROOT/'examples/mermaid'/(name + '.mmd')).read_bytes()
        terms = b''.join(b'(consL Nat ' + b'(succ '*c + b'zero' + b')'*c + b' ' for c in raw)
        return terms + b'(nilL Nat)' + b')'*len(raw)

    args = [ROOT/'form', '--eval', ROOT/'FormLang/DiagramSamples.form', 'dSampleInputs']
    out = subprocess.check_output(args, cwd=directory, env={'PATH': ''}, timeout=300)
    expected = b'(pair (List Nat) (List Nat) ' + literal('retry') + b' ' + literal('build') + b')\n'
    check(out == expected, 'sample proof inputs differ from retry.mmd or build.mmd')

    for name in CASES:
        src = ROOT/'examples/mermaid'/(name + '.mmd')
        data = render(src)
        if name in ('retry', 'build'):
            check(data == src.with_suffix('.svg').read_bytes(), f'stale documented SVG: {name}')
        (directory/(name + '.svg')).write_bytes(data)
    inspect_directory(directory, regression=True)

    src = directory/'input.mmd'
    src.write_bytes(b'graph TD; A --> B')
    check(render(src) == (directory/'tiny.svg').read_bytes(), 'TD or implicit final line break')
    src.write_bytes(b'%% graph\r\ngraph RL;A([Start])---B-.->|go|C==>D<-->E["<&>\'s"]\r\nB[New]')
    data = render(src)
    check(b'&lt;&amp;&gt;&apos;s' in data, 'XML escaping')
    root = ET.fromstring(data)
    check([t.text for t in root.iter(NS+'text')] == ['go', 'Start', 'New', 'C', 'D', "<&>'s"],
          'escaped labels, comments or node redefinition')
    a, b, c, d = root.iter(NS+'polyline')
    check('marker-end' not in a.attrib and 'stroke-dasharray' in b.attrib and
          float(c.get('stroke-width')) > float(a.get('stroke-width')) and
          d.get('marker-start') == d.get('marker-end') == 'url(#form-grid-head)', 'edge styles')
    check(points(a)[0][0] > points(a)[-1][0], 'RL direction')
    # The five simultaneous sinks force the non-exhaustive branch (5! > 24).
    src.write_bytes(b'graph BT;A-->B;A-->C;A-->D;A-->E;A-->F')
    root = ET.fromstring(render(src))
    wires = list(root.iter(NS+'polyline'))
    check(len(wires) == 5 and all(points(w)[0][1] > points(w)[-1][1] for w in wires), 'BT fanout')
    src.write_bytes(b'graph TD;X[First];X[Same];Y[Same];Z;X--same-->Y')
    root = ET.fromstring(render(src))
    check([t.text for t in root.iter(NS+'text')] == ['same', 'Same', 'Same', 'Z'],
          'distinct IDs, isolated vertex or infix title')
    for bad in (b'', b'graph TB', b'sequenceDiagram\nA-->B', b'graph LR;A-->B-->',
                b'graph TB;A-->B;C[unfinished', b'graph LR;A-->||B', b'graph RL;A[\xff]',
                b'graph TB;A\0B', b'graph LR;A\n%%{bad}', b'graph LR;A-->B\nclick A "x"'):
        src.write_bytes(bad)
        render(src, reject=True)
    print('PASS: raw diagrams, edge styles, directions, escaped labels and complete rejections')


if __name__ == '__main__':
    if len(sys.argv) == 2:
        inspect_directory(Path(sys.argv[1]))
    elif len(sys.argv) == 1:
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            run_filter(Path(tmp).resolve())
    else:
        sys.exit(f'usage: {sys.argv[0]} [DIRECTORY]')
