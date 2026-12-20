#!/usr/bin/env python3
"""Compile actual HAL source, substituting host hooks for privileged operations."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import form_eval_bll

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('kernel', nargs='?', type=Path,
                    default=Path(os.getenv('RUST_KERNEL', HERE.parent.parent / 'rust-kernel')))
args = parser.parse_args()
src = args.kernel.resolve() / 'crates/hal/src'


def form_table(root):
    """Decision table from FormLang/TsoReclaim.form (binary evaluators proved
    equal to the unary blocks/mayRetire). Row = 2 block + release."""
    chk = subprocess.run(['./form', '--check', 'FormLang/TsoReclaim.form'], cwd=root,
                         capture_output=True, text=True)
    if chk.returncode or 'by term' not in chk.stdout:
        raise SystemExit('form --check TsoReclaim failed: ' + (chk.stdout + chk.stderr)[-300:])
    r = subprocess.run(['./form', '--eval', 'FormLang/TsoReclaim.form', 'rcTable'], cwd=root,
                       capture_output=True, text=True)
    if r.returncode:
        raise SystemExit('form --eval rcTable failed: ' + (r.stdout + r.stderr)[-300:])
    b = lambda x: 'true' if x else 'false'
    return ''.join(f'{b(v >> 1)} {b(v & 1)}\n' for v in form_eval_bll.bl(r.stdout))


def form_mutant():
    # DATA mutant: weaken the strict sequence test; the proof may_retire_b must reject it.
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as t:
        root = Path(t)
        shutil.copytree(HERE.parent / 'FormLang', root / 'FormLang', ignore=shutil.ignore_patterns('*.olean', '.lake'))
        shutil.copy(HERE.parent / 'form', root / 'form')
        p = root / 'FormLang/TsoReclaim.form'
        s = p.read_text()
        a = '(neq lroot aroot) (trLtB lseq aseq))'
        assert s.count(a) == 1
        p.write_text(s.replace(a, '(neq lroot aroot) (nleB lseq aseq))'))
        r = subprocess.run(['./form', '--check', 'FormLang/TsoReclaim.form'], cwd=root,
                           capture_output=True, text=True)
        if r.returncode == 0 or 'may_retire_b' not in r.stdout + r.stderr:
            raise SystemExit('Form mutant (<= for <) not rejected at may_retire_b')
        print('rejected: form seq-le mutant at may_retire_b')


def item(text, start):
    # Pick the first (x86_64) definition, not the cfg(host) fallback. Fail closed
    # on unexpected formatting. These functions close at their original indent.
    first = text.index('\n' + start) + 1
    indent = start[:len(start) - len(start.lstrip())]
    end = '\n' + indent + '}'
    return text[first:text.index(end, first) + len(end)]


def ordered(text, *parts):
    pos = 0
    for part in parts:
        pos = text.index(part, pos) + len(part)


paging = (src / 'paging.rs').read_text()
tlb = (src / 'tlb.rs').read_text()
ordered(item(paging, '    pub(super) unsafe fn write_cr3('), 'pinned_irq_off(', 'note_cr3(',
        'take_pending(', 'reuse_flush(p)', 'invpcid_single_ctx(k)', 'invpcid_single_ctx(u)', 'asm!("mov cr3,')
for fn in ['flush_root_cpus', 'flush_all_cpus_scoped']:
    ordered(item(tlb, 'pub fn ' + fn + '('), 'hw::flush_all();', 'flush_page_targets(')
ordered(item(tlb, 'fn flush_page_targets('), 'acquire_step(&mut w)', 'w.guard else',
        'shootdown_rounds(&mut generation, &mut a, va, SPINS, TIMEOUT_RETRIES)')
responder = item(tlb, 'impl Responder for X86Responder {')
ordered(item(responder, '    fn read_gen(&mut self)'), 'GEN.read()')
ordered(item(responder, '    fn flush_all('), 'hw::flush_all();', 'prune_roots(')
ordered(item(responder, '    fn ack('), 'GEN.ack(cpu, generation);')

modules = ('tlb_ack', 'tlb_protocol', 'rootset_plan', 'tlb_plan', 'pcid_reuse', 'tlb_retire', 'pt_core')
mutants = [
    ('tlb_retire', 'leaf_seq < ack_seq', 'leaf_seq <= ack_seq', 'saturated'),
    ('tlb_retire', 'ok && leaf_root == ack_root', 'ok && leaf_root != 0', 'wrong-root'),
    ('tlb_retire', 'ok && leaf_root == ack_root', 'true && leaf_root == ack_root', 'timeout'),
    ('tlb_ack', 'target && acked < g', 'target && acked + 1 < g', 'old-ack'),
    ('tlb_ack', 'let g = r.read_gen();\n    r.flush_all();',
     'r.flush_all();\n    let g = r.read_gen();', 'late-sample'),
    ('pt_core', 'let eligible = e & FLAG_SHARED != 0 && e & (COW_SOFT | FLAG_WRITABLE) == 0;',
     'let eligible = e & FLAG_SHARED != 0 && e & FLAG_WRITABLE == 0;', 'shared-marker'),
    ('pcid_reuse', '(p, p | USER_BIT)', '(p, p)', 'partner'),
    ('tlb_plan', '        FlushOp::InvpcidAll\n', '        FlushOp::Cr3Reload\n', 'full'),
]

with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    work = Path(tmp)
    for name in modules:
        shutil.copyfile(src / (name + '.rs'), work / (name + '.rs'))
    (work / 'paging_items.rs').write_text('\n'.join(item(paging, key) for key in (
        'pub enum Unmapped ', 'pub struct StaleLeaf ', 'pub struct FlushAck ',
        'fn stale_tick()', 'fn stale_tick_from(')))
    (work / 'active.rs').write_text('\n'.join(item(paging, '    pub fn ' + name + '(')
        for name in ('unmap_4k_stale', 'flush_stale', 'retire_stale')))
    shutil.copyfile(HERE / 'tso-reclaim.rs', work / 'main.rs')

    def run():
        subprocess.run(['rustc', '--edition=2024', 'main.rs', '-o', 'check'], cwd=work, check=True)
        return subprocess.run([work / 'check'], cwd=work, text=True, capture_output=True, timeout=15)

    good = run()
    if good.returncode:
        raise SystemExit(good.stderr)
    print(good.stdout.strip())
    rust = subprocess.check_output([work / 'check', 'table'], text=True)
    form = form_table(HERE.parent)
    if rust != form or len(rust.splitlines()) != 100:
        raise SystemExit('HAL and Form decision tables differ')
    print('HAL and Form agree on 100 ACK/retirement decision pairs')
    form_mutant()
    for name, before, after, marker in mutants:
        path = work / (name + '.rs')
        clean = path.read_text()
        if before not in clean:
            raise SystemExit(f'missing mutation site: {before}')
        path.write_text(clean.replace(before, after))
        result = run()
        path.write_text(clean)
        if result.returncode == 0 or marker not in result.stderr:
            raise SystemExit(f'mutant {marker} did not trigger expected failure: {result.stderr}')
        print('rejected:', marker)
