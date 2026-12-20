// Optional offline test: node scripts/test-mermaid-reader.mjs NODE_MODULES CHROMIUM
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createRequire } from 'node:module';
import { resolve } from 'node:path';

const [, , modules, executable] = process.argv;
assert(modules && executable, 'usage: node scripts/test-mermaid-reader.mjs NODE_MODULES CHROMIUM');
const require = createRequire(import.meta.url);
const { chromium } = require(resolve(modules, 'playwright-core'));
const retry = require('../examples/mermaid/retry.json');
const custom = {
  direction: 'BT',
  nodes: [
    { shape: 'round', label: 'end' },
    { shape: 'diamond', label: 'x/y = (A+1), z-2.5!' },
    { shape: 'box', label: 'end' }, // isolated, despite the repeated label
  ],
  edges: [
    { from: 0, to: 1, label: 'First' },
    { from: 1, to: 1, label: 'Again' },
    { from: 0, to: 1, label: 'Second' },
  ],
};
const carry = {
  direction: 'RL',
  nodes: Array.from({ length: 11 }, (_, i) => ({ label: `Node ${i}` })),
  edges: [{ from: 10, to: 9 }, { from: 10, to: 9 }],
};
const charts = [retry, custom, carry, { ...retry, direction: 'TB' }].map(graph => ({
  graph,
  source: execFileSync('python3', ['scripts/mermaid.py'], {
    cwd: new URL('../', import.meta.url), input: JSON.stringify(graph), encoding: 'utf8',
  }),
}));

const browser = await chromium.launch({ executablePath: resolve(executable) });
try {
  for (const [pkg, version] of [['mermaid11', '11.12.2'], ['mermaid', '13.0.0']]) {
    assert.equal(require(resolve(modules, pkg, 'package.json')).version, version);
    const page = await browser.newPage({ offline: true });
    await page.addScriptTag({ path: resolve(modules, pkg, 'dist/mermaid.min.js') });
    await page.evaluate(() => mermaid.initialize({ startOnLoad: false, securityLevel: 'strict' }));
    for (const { graph, source } of charts) {
      const result = await page.evaluate(async ({ source, pkg }) => {
        const { svg } = await mermaid.render('chart', source);
        const doc = new DOMParser().parseFromString(svg, 'image/svg+xml');
        const labels = selector => Array.from(doc.querySelectorAll(selector), el => el.textContent).sort();
        // A loop can use several paths in 11. Check geometry, not path counts.
        const link = doc.querySelector('path.flowchart-link[d], .flowchart-link path[d]');
        if (!(doc.documentElement instanceof SVGSVGElement) || !link?.getAttribute('d')) {
          throw new Error('Expected an SVG flowchart with a rendered link');
        }
        // Mermaid 13 exposes a prepared model instead of mermaidAPI's diagram DB.
        let model;
        if (pkg === 'mermaid11') {
          const { db } = await mermaid.mermaidAPI.getDiagramFromText(source);
          model = { direction: db.getDirection(), vertices: [...db.getVertices().values()], edges: db.getEdges() };
        } else {
          model = (await mermaid.prepare(source)).parse.model;
        }
        return {
          labels: labels('.node'), captions: labels('g.edgeLabel').filter(Boolean),
          direction: model.direction,
          nodes: model.vertices.map(v => [v.id, v.text, v.type]),
          edges: model.edges.map(e => [e.start, e.end, e.text, e.type]),
        };
      }, { source, pkg });
      const shapes = { box: 'square', round: 'round', diamond: 'diamond' };
      assert.deepEqual(result, {
        labels: graph.nodes.map(n => n.label).sort(),
        captions: graph.edges.map(e => e.label).filter(Boolean).sort(),
        direction: graph.direction,
        nodes: graph.nodes.map((n, i) => [`n${i}`, n.label, shapes[n.shape ?? 'box']]),
        edges: graph.edges.map(e => [`n${e.from}`, `n${e.to}`, e.label ?? '', 'arrow_point']),
      });
    }
    await page.close();
    console.log(`Mermaid ${version}: ${charts.length} flowcharts passed graph and SVG checks`);
  }
} finally {
  await browser.close();
}
