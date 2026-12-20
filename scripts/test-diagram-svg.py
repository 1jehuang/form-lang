#!/usr/bin/env python3
"""Run the real byte filter, or inspect four existing SVGs in a directory."""
from itertools import combinations, product
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple
import xml.etree.ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
# Regression ceiling for the illustrated examples, not the --filter ABI
# limit or an approved release policy.
SAMPLE_CAP = 4096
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

# Additional graph programs for the byte filter only. Contact and cross
# once painted identical wires despite disagreeing about two destinations.
SIX = [('rect', c) for c in 'ABCDEF']
ADVERSARIES = {
    # A different upstream depth and unequal wing sizes, then a transposed
    # bank and a backwards fold with different shapes and edge order.
    'tall': (b'graph TD; A-->Q; Q-->B[Long name here]; Q-->C; Q-->D; B-->E{Check}; C-->E; D-->E\n',
             [('rect', s) for s in ('A', 'Q', 'Long name here', 'C', 'D')] + [('diamond', 'Check')],
             [(0, 1, ''), (1, 2, ''), (1, 3, ''), (1, 4, ''), (2, 5, ''), (3, 5, ''), (4, 5, '')]),
    'side': (b'graph LR; A-->B; A-->C; A-->D; B-->E; C-->E; D-->E\n', SIX[:5],
             [(0, 1, ''), (0, 2, ''), (0, 3, ''), (1, 4, ''), (2, 4, ''), (3, 4, '')]),
    'flip': (b'graph BT; A-->B; A-->C; A-->D; B-->G{Check}; C-->G; D-->G; G-->S; G-->R; R-->A\n',
             SIX[:4] + [('diamond', 'Check'), ('rect', 'S'), ('rect', 'R')],
             [(0, 1, ''), (0, 2, ''), (0, 3, ''), (1, 4, ''), (2, 4, ''), (3, 4, ''),
              (4, 5, ''), (4, 6, ''), (6, 0, '')]),
    'twins': (b'graph TB; A-->B; A-->B\n', SIX[:2], [(0, 1, '')] * 2),
    'triple': (b'graph TB; A-->B; A-->B; A-->B\n', SIX[:2], [(0, 1, '')] * 3),
    'shortcut': (b'graph TB; A-->B-->C; A-->C', SIX[:3], [(0, 1, ''), (1, 2, ''), (0, 2, '')]),
    'contact': (b'graph TD; A-->B; A-->C; D-->E; F-->E\n', SIX,
                [(0, 1, ''), (0, 2, ''), (3, 4, ''), (5, 4, '')]),
    'cross': (b'graph TD; A-->B; C; D; A-->E; D-->C; F-->E\n', SIX,
              [(0, 1, ''), (0, 4, ''), (3, 2, ''), (5, 4, '')]),
    'loopplus': (b'graph TD; X-->X; Y-->|a|P; Y-->Q\n', [('rect', c) for c in 'XYPQ'],
                 [(0, 0, ''), (1, 2, 'a'), (1, 3, '')]),
    'three': (b'graph TD; A[abcdefghijkl]-->|test|B; A-->B; A-->C\n',
              [('rect', 'abcdefghijkl'), ('rect', 'B'), ('rect', 'C')],
              [(0, 1, 'test'), (0, 1, ''), (0, 2, '')]),
}

# (overlaps, proper crossings, changes of heading, length, width + height)
# Retain the original score and shared-length regression ceilings.
BASELINES = {'tiny': (0, 0, 0, 16, 96), 'retry': (0, 0, 5, 188, 208),
             'build': (1, 0, 11, 524, 262), 'labels': (0, 0, 7, 255, 160)}

# DiagramIntent.dObjective on these fixtures, not a bound on arbitrary drawings.
OBJECTIVES = {'tiny': (0, 0, 0, 0, 0, 0, 16, 0, 96), 'retry': (1, 0, 0, 0, 3, 1, 99, 0, 168),
              'build': (1, 1, 2, 0, 4, 1, 334, 0, 234), 'labels': (1, 0, 0, 0, 7, 1, 237, 0, 153)}

NS = '{http://www.w3.org/2000/svg}'
PAINT = ' fill stroke stroke-linejoin stroke-width'
ATTRS = {
    'svg': ('width height viewBox role font-family font-size font-weight fill stroke-width '
            'stroke-linejoin text-anchor {http://www.w3.org/XML/1998/namespace}space'),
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

    def apart(self, b, gap=1):
        return (self.right + gap <= b.left or b.right + gap <= self.left or
                self.bottom + gap <= b.top or b.bottom + gap <= self.top)

    def hosted_by(self, s):
        # One orthogonal leg through the center, with room on both ends.
        return s.contains(*self.center) and (
            (s.left + 3 <= self.left and self.right + 3 <= s.right) or
            (s.top + 3 <= self.top and self.bottom + 3 <= s.bottom))

    def crosses(self, b):
        # For two orthogonal legs, neither an endpoint nor a T counts.
        return (self.left < b.right and b.left < self.right and
                self.top < b.bottom and b.top < self.bottom)

    def shared(self, b):
        if self.top == self.bottom == b.top == b.bottom:
            return max(0, min(self.right, b.right) - max(self.left, b.left))
        if self.left == self.right == b.left == b.right:
            return max(0, min(self.bottom, b.bottom) - max(self.top, b.top))
        return 0

    def port(self, p, neighbor, minimum):
        # Straight sides admit offset ports. Circles and diamonds require the four extrema.
        x, y = p
        u, v = neighbor
        if x == u:
            return (self.left + self.inset_x <= x <= self.right - self.inset_x and
                    (v + minimum <= y == self.top or v - minimum >= y == self.bottom))
        return (y == v and self.top + self.inset_y <= y <= self.bottom - self.inset_y and
                (u + minimum <= x == self.left or u - minimum >= x == self.right))


def panel(root, g, key, index, kind, caption):
    check(metadata(g) == {key: str(index)}, f'wrong {key} order at {index}')
    s, t = children(g, {'round': 'rect', 'diamond': 'polygon'}.get(kind, kind), 'text')
    a = s.attrib
    n = len(caption)
    if kind == 'circle':
        x, y, r = int(a['cx']), int(a['cy']), int(a['r'])
        check(r == max(8, n+3), f'wrong circle radius: {caption}')
        box = Box(x-r, y-r, x+r, y+r, r, r)
    elif kind == 'diamond':
        top, right, bottom, left = points(s)
        x, y = top[0], right[1]
        box = Box(left[0], top[1], right[0], bottom[1], right[0]-x, bottom[1]-y)
        check(bottom[0] == x and left[1] == y and box.center == (x, y), 'not a diamond')
        check((box.inset_x, box.inset_y) == (max(14, n+n//3+6), 10), f'wrong diamond: {caption}')
    else:
        x, y, w, h = (int(a[k]) for k in ('x', 'y', 'width', 'height'))
        r = float(s.get('rx', '0'))
        size = ((2*n+4, 6, 1.5) if key == 'data-label' else
                (max(24, 2*n+8), 12, 2 if kind == 'round' else 0))
        check((w, h, r) == size, f'wrong rectangle or corners: {caption}')
        if not r:
            check(s.get('stroke-linejoin', root.get('stroke-linejoin')) == 'miter', 'rounded square corners')
        box = Box(x, y, x+w, y+h, max(1, r), max(1, r))
    check(t.text == caption and t.get('text-anchor', root.get('text-anchor')) == 'middle' and
          t.get('dominant-baseline') == 'central' and
          (int(t.attrib['x']), int(t.attrib['y'])) == box.center, f'missing or displaced {caption!r}')
    check(0 < 2*n == float(t.attrib['textLength']) < box.right - box.left and
          t.get('lengthAdjust') == 'spacingAndGlyphs' and
          g.get('font-weight', root.get('font-weight')) == ('500' if key == 'data-label' else '600') and
          0 < float(root.attrib['font-size']) < box.bottom - box.top, f'text does not fit: {caption}')
    check(a['fill'] != 'none' and g.get('fill', root.attrib['fill']) not in ('none', a['fill']) and
          a['stroke'] != 'none' and float(a.get('stroke-width', root.get('stroke-width'))) > 0, f'invisible {caption}')
    return box


def measure(w, h, direction, nodes, labels, routes, edges):
    """Check DiagramProblem's hard guards before pricing any of the ink."""
    frame = Box(1, 1, w-1, h-1)
    boxes = nodes + list(labels.values())
    for b in boxes:
        check(frame.contains(b.left, b.top) and frame.contains(b.right, b.bottom), 'clipped box')
    check(all(a.apart(b, 3) for a, b in combinations(boxes, 2)), 'panel clearance below three')

    tracks = []
    turns = distance = 0
    for i, route in enumerate(routes):
        src, dst, _ = edges[i]
        check(all(frame.contains(*p) for p in route), f'edge {i} clipped')
        # These are all single-headed arrows. The normal terminal legs clear
        # their own boxes except at the port itself, even for a single leg.
        check(nodes[src].port(route[0], route[1], 1) and nodes[dst].port(route[-1], route[-2], 3),
              f'edge {i} ports or arrow clearance')
        legs = []
        for k, ((x, y), (u, v)) in enumerate(zip(route, route[1:])):
            check((x == u) != (y == v), f'edge {i} diagonal or empty segment')
            s = Box(min(x, u), min(y, v), max(x, u), max(y, v))
            check(all((k == 0 and j == src) or (k == len(route)-2 and j == dst) or s.apart(b, 2)
                      for j, b in enumerate(nodes)), f'edge {i} touches node away from port')
            if k:
                check(all(Box(x, y, x, y).apart(b, 2) for b in nodes), f'edge {i} elbow too close to node')
                check((route[k-1][0] == x) != (x == u), f'edge {i} redundant split or reversal')
                check(all(s.apart(t) for t in legs[:-1]), f'edge {i} self-contact')
                turns += 1
            distance += abs(x - u) + abs(y - v)
            legs.append(s)
        tracks.append(legs)

    runs = shared = crossings = 0
    for i, j in combinations(range(len(routes)), 2):
        a, b = routes[i], routes[j]
        check(a != b, f'duplicate paths {i} and {j}')
        for (x, y), (u, v) in product((a[0], a[-1]), (b[0], b[-1])):
            check(max(abs(x-u), abs(y-v)) not in (1, 2), f'insufficient dock pitch on {i} and {j}')
        for (k, s), (m, t) in product(enumerate(tracks[i]), enumerate(tracks[j])):
            # Noninitial legs start at elbows. Coincident elbows must agree
            # on a predecessor or successor, not swap destinations at a +.
            if k and m and a[k] == b[m]:
                check(a[k-1] == b[m-1] or a[k+1] == b[m+1], f'ambiguous join on {i} and {j}')
            length = s.shared(t)
            if length:
                check(a[k] == b[m] == a[0] == b[0] or a[k+1] == b[m+1] == a[-1] == b[-1],
                      f'illicit shared stem on {i} and {j}')
                check(length >= 2, f'undersized shared stem on {i} and {j}')
                runs += 1
                shared += length
            crossings += s.crosses(t)

    for i, b in labels.items():
        hits = [s for s in tracks[i] if not s.apart(b, 2)]
        check(len(hits) == 1 and b.hosted_by(hits[0]), f'label {i} lacks isolated centered host')
        check(all(s.apart(b, 2) for j, track in enumerate(tracks) if j != i for s in track),
              f'label {i} touches another wire')

    # Count non-loop arrow occurrences, not endpoint pairs. Only node
    # envelopes pay for missing the preferred eight-unit frame inset.
    def gap(a, b):
        if direction in ('BT', 'RL'):
            a, b = b, a
        return b.left - a.right if direction in ('LR', 'RL') else b.top - a.bottom

    gaps = [gap(nodes[u], nodes[v]) for u, v, _ in edges if u != v]
    unpadded = sum(min(b.left, b.top, w-b.right, h-b.bottom) < 8 for b in nodes)
    return (sum(g < 1 for g in gaps), runs, shared, crossings, turns, sum(g < 16 for g in gaps),
            distance, unpadded, w + h)


def inspect(name, root, regression=False):
    if name in CASES:
        direction, vertices, edges = CASES[name]
    else:
        data, vertices, edges = ADVERSARIES[name]
        direction = data.split(b';')[0].split()[1].decode().replace('TD', 'TB')
    captions = {i: c for i, (_, _, c) in enumerate(edges) if c}
    check(root.tag == 'svg' and root.get('role') == 'img', 'expected SVG image')
    check(root.get('{http://www.w3.org/XML/1998/namespace}space') == 'preserve', 'whitespace contract')
    x, y, w, h = map(int, root.attrib['viewBox'].split())
    width, height = int(root.attrib['width']), int(root.attrib['height'])
    check(x == y == 0 and min(w, h) > 0 and (width, height) == (4*w, 4*h), 'bad dimensions')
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
              float(line.get('stroke-width', root.get('stroke-width'))) == .42 and
              line.get('stroke-linejoin', root.get('stroke-linejoin')) == 'round' and
              line.get('marker-end') == f"url(#{marker.attrib['id']})", f'edge {i} style')
        routes.append(points(line))

    labels = {i: panel(root, next(groups), 'data-label', i, 'round', c) for i, c in captions.items()}
    nodes = [panel(root, next(groups), 'data-node', i, k, c) for i, (k, c) in enumerate(vertices)]
    axis = 0 if direction in ('LR', 'RL') else 1
    src, dst = next((u, v) for u, v, _ in edges if u != v)
    if direction in ('BT', 'RL'):
        src, dst = dst, src
    check(nodes[src].center[axis] < nodes[dst].center[axis], f'wrong flow direction {direction}')
    objective = measure(w, h, direction, nodes, labels, routes, edges)
    _, runs, shared, crossings, turns, _, distance, _, canvas = objective
    score = (runs, crossings, turns, distance, canvas)
    if name in ('side', 'tall', 'flip'):
        target = {'side': (0, 0, 0, 0, 2, 0, 207, 0, 191), 'tall': (0, 0, 0, 0, 2, 0, 183, 0, 215),
                  'flip': OBJECTIVES['build']}
        check(objective == target[name], f'{name}: bank score {objective} vs {target[name]}')
    if regression:
        check(score <= BASELINES[name], f'{name} layout regression: {score} vs {BASELINES[name]}')
        if score[:2] == BASELINES[name][:2]:
            check(shared <= (2 if name == 'build' else 0), f'{name} shared stem grew')
        check(objective == OBJECTIVES[name], f'{name} objective {objective} vs {OBJECTIVES[name]}')
    return (f'viewBox={w}x{h} nodes={len(nodes)} arrows={len(edges)} labels={len(labels)} '
            f'proper_crossings={crossings} shared_runs={runs} shared_units={shared} '
            f'score={score} objective={objective}')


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


def reject_damage(name, root, reason):
    try:
        inspect(name, root)
    except ValueError as exc:
        check(reason in str(exc), f'{name}: expected {reason}, got {exc}')
    else:
        raise ValueError(f'{name}: accepted damaged SVG ({reason})')


def inspect_directory(directory, regression=False):
    for name in CASES:
        file = directory / (name + '.svg')
        try:
            root = load(file)
            print(f'{name}: bytes={file.stat().st_size} {inspect(name, root, regression)}')
            # Rejection controls on the actual XML, without touching the files.
            if name == 'tiny':
                del root[-1]
                reject_damage(name, root, 'unexpected contents of svg')
            elif name == 'retry':
                text = root.find('g[@data-label]/text')
                text.set('x', str(int(text.get('x')) + 1))
                reject_damage(name, root, 'missing or displaced')
            elif regression and name == 'labels':
                go, again, _, back = root.iter('polyline')
                saved = again.get('points')
                again.set('points', go.get('points'))
                reject_damage(name, root, 'duplicate paths')
                again.set('points', saved)
                back.set('points', ' '.join(reversed(go.get('points').split())))
                reject_damage(name, root, 'illicit shared stem')
        except (ValueError, KeyError, OSError, ET.ParseError) as exc:
            sys.exit(f'{file}: {exc}')


def ink(root):
    # Union of undirected unit intervals. Splitting, swapping or reordering
    # wires (or changing only their metadata) cannot distinguish the graphs.
    units = set()
    for line in root.iter('polyline'):
        route = points(line)
        for (x, y), (u, v) in zip(route, route[1:]):
            units.update(('H', t, y) for t in range(min(x, u), max(x, u)))
            units.update(('V', x, t) for t in range(min(y, v), max(y, v)))
    return units


def check_adversaries(directory, render):
    roots = {}
    for name, (data, _, _) in ADVERSARIES.items():
        src = directory / (name + '.mmd')
        svg = src.with_suffix('.svg')
        src.write_bytes(data)
        svg.write_bytes(render(src))
        roots[name] = load(svg)
        print(f'{name}: {inspect(name, roots[name])}')
    check(ink(roots['contact']) != ink(roots['cross']), 'different destinations painted identical wires')

    for name in ('twins', 'triple'):
        paths = [points(line) for line in roots[name].iter('polyline')]
        check(all(len(p) == 2 and p[1][1] - p[0][1] == 16 for p in paths), f'{name}: indirect lanes')
        xs = [p[0][0] for p in paths]
        check(all(b-a == 4 for a, b in zip(xs, xs[1:])), f'{name}: asymmetric lanes')
    line = next(roots['twins'].iter('polyline'))
    line.set('points', ' '.join(f'{x+2},{y}' for x, y in points(line)))
    reject_damage('twins', roots['twins'], 'insufficient dock pitch')

    # Restore the ambiguous contact by routing both elbows on the midline.
    contact = roots['contact']
    for line in list(contact.iter('polyline'))[1:3]:
        path = points(line)
        (x, y), (u, v) = path[0], path[-1]
        mid = (y + v) // 2
        line.set('points', f'{x},{y} {x},{mid} {u},{mid} {u},{v}')
    reject_damage('contact', contact, 'ambiguous join')

    # Leave the caption centered but only two units clear of the arrow tip.
    loop = roots['loopplus']
    label = loop.find('g[@data-label]')
    tip = points(loop.find('g[@data-edge="1"]/polyline'))[-1][1]
    dy = tip - 2 - int(label[0].get('y')) - int(label[0].get('height'))
    for part in label:
        part.set('y', str(int(part.get('y')) + dy))
    reject_damage('loopplus', loop, 'panel clearance below three')
    # At the other end the host bends. A two-unit margin there violates
    # caption clearance even though every panel pair has enough space.
    elbow = points(loop.find('g[@data-edge="1"]/polyline'))[-2][1]
    dy = elbow + 2 - int(label[0].get('y'))
    for part in label:
        part.set('y', str(int(part.get('y')) + dy))
    reject_damage('loopplus', loop, 'isolated centered host')

    # Graze the closed caption boundary without crossing its open interior.
    three = roots['three']
    tag, text = three.find('g[@data-label]')
    x = int(tag.get('x')) + int(tag.get('width'))
    mid = int(text.get('y'))
    line = three.find('g[@data-edge="2"]/polyline')
    path = points(line)
    (_, y), (u, v) = path[0], path[-1]
    line.set('points', f'{x},{y} {x},{mid} {u},{mid} {u},{v}')
    reject_damage('three', three, 'touches another wire')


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
        raw = (ADVERSARIES[name][0] if name in ADVERSARIES else
               (ROOT/'examples/mermaid'/(name + '.mmd')).read_bytes())
        terms = b''.join(b'(consL Nat ' + b'(succ '*c + b'zero' + b')'*c + b' ' for c in raw)
        return terms + b'(nilL Nat)' + b')'*len(raw)

    def evaluate(module, term):
        args = [ROOT/'form', '--eval', ROOT/'FormLang'/f'{module}.form', term]
        return subprocess.check_output(args, cwd=directory, env={'PATH': ''}, timeout=300)

    check(evaluate('DiagramGlobalSamples', 'dTinyInput') == literal('tiny') + b'\n',
          'global proof input differs from tiny.mmd')
    check(evaluate('DiagramShortcutTests', 'dShortcutInput') == literal('shortcut') + b'\n',
          'counterexample input differs from the shortcut test')
    out = evaluate('DiagramSamples', 'dSampleInputs')
    expected = b'(pair (List Nat) (List Nat) ' + literal('retry') + b' ' + literal('build') + b')\n'
    check(out == expected, 'sample proof inputs differ from retry.mmd or build.mmd')

    for name in CASES:
        src = ROOT/'examples/mermaid'/(name + '.mmd')
        data = render(src)
        if name in ('retry', 'build'):
            check(0 < len(data) <= SAMPLE_CAP, f'{name}: {len(data)} bytes outside 1..{SAMPLE_CAP}')
            check(data == src.with_suffix('.svg').read_bytes(), f'stale documented SVG: {name}')
        (directory/(name + '.svg')).write_bytes(data)
    inspect_directory(directory, regression=True)
    check_adversaries(directory, render)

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
          float(c.get('stroke-width')) > float(a.get('stroke-width', root.get('stroke-width'))) and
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
