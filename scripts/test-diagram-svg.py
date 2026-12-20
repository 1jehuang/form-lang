#!/usr/bin/env python3
"""External regression checks on emitted SVGs, not a renderer or a proof."""
from itertools import combinations
from pathlib import Path
import re
import sys
from typing import NamedTuple
import xml.etree.ElementTree as ET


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


def inspect(name, root):
    direction, vertices, edges = CASES[name]
    captions = {i: c for i, (_, _, c) in enumerate(edges) if c}
    check(root.tag == 'svg' and root.get('role') == 'img', 'expected SVG image')
    x, y, w, h = map(int, root.attrib['viewBox'].split())
    width, height = int(root.attrib['width']), int(root.attrib['height'])
    check(x == y == 0 and min(w, h, width, height) > 0 and width*h == height*w, 'bad dimensions')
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
    check(not any(a.overlaps(b) for a, b in combinations(boxes, 2)), 'overlapping boxes')

    segments = []
    for i, route in enumerate(routes):
        src, dst, _ = edges[i]
        check(nodes[src].port(route[0], route[1]) and nodes[dst].port(route[-1], route[-2]),
              f'edge {i} ports')
        check(all(canvas.contains(*p) for p in route), f'edge {i} out of bounds')
        obstacles = nodes + [b for j, b in labels.items() if j != i]
        for (x, y), (u, v) in zip(route, route[1:]):
            check((x == u) != (y == v), f'edge {i} diagonal or empty segment')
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
    return (f'viewBox={w}x{h} nodes={len(nodes)} arrows={len(edges)} labels={len(labels)} '
            f'proper_crossings={crossings} shared_runs={sum(n > 0 for n in shared)} '
            f'shared_units={sum(shared)}')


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


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(f'usage: {sys.argv[0]} DIRECTORY')
    for name in CASES:
        file = Path(sys.argv[1]) / (name + '.svg')
        try:
            root = load(file)
            print(f'{name}: {inspect(name, root)}')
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
