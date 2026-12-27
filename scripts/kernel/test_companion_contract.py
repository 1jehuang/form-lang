"""Check frozen companion equalities before, during and after one plan edit."""

from pathlib import Path
import re
import subprocess
import tempfile
import time

KERNEL = Path(__file__).resolve().parent
FORM = KERNEL.parents[1] / "form"

BIND = (
    ('Assembly', '      (lt in_p in_e', '      (lt in_e in_p'),
    ('Backing', 'read64 v_a1 (lit 0x0) (fun (v_a2 : V) =>', 'read64 v_a1 (lit 0x1) (fun (v_a2 : V) =>'),
    ('Book', '  read64 in_spot (lit 0x8) (fun (v_serial0', '  read64 in_spot (lit 0x0) (fun (v_serial0'),
    ('Budget', 'let v_v2 := shr in_v (lit 0x8);', 'let v_v2 := shr in_v (lit 0x7);'),
    ('Charge', 'eq v_x0 in_n', 'eq v_x0 in_s'),
    ('Claim', 'eq v_c1 (lit 0x20)', 'eq v_c1 (lit 0x21)'),
    ('Constants', 'let v_v22 := plus v_v21 in_d;', 'let v_v22 := plus v_v21 in_base;'),
    ('Cover', '    (lt (lit 0xc3c1) in_serial', '    (eq (lit 0xc3c1) in_serial'),
    ('Entry', '    let v_p2 := plus in_p (lit 0x1);', '    let v_p2 := plus in_p (lit 0x2);'),
    ('Extents', '    (lt (lit 0x1006cf) in_pc', '    (lt (lit 0x1006ce) in_pc'),
    ('Fence', 'read64 v_p6 (lit 0x0) (fun (v_p7 : V) =>', 'read64 v_p6 (lit 0x1) (fun (v_p7 : V) =>'),
    ('Fixed', 'use_bcTape in_ctx in_pc (lit 0x5) (fun (v_p0 : V) =>', 'use_bcTape in_ctx in_pc (lit 0x1) (fun (v_p0 : V) =>'),
    ('Focus', 'use_bindNumber v_out24 in_serial', 'use_bindNumber v_out24 in_first'),
    ('Gates', 'use_bindWord in_k (lit 0x8) v_out1 (', 'use_bindWord in_k (lit 0x4) v_out1 ('),
    ('Goal', '  write8 in_p (lit 0x0) in_c', '  write8 in_p (lit 0x1) in_c'),
    ('Head', 'read64 in_ctx (lit 0x60) (fun (v_pc0 : V) =>', 'read64 in_ctx (lit 0x1) (fun (v_pc0 : V) =>'),
    ('Headings', 'let v_limit1 := plus in_base in_size;', 'let v_limit1 := plus in_base in_base;'),
    ('Image', '  lt in_size (lit 0x34)', '  lt in_size (lit 0x35)'),
    ('Join', '(to_emit in_p in_i at_buPacked)))', '(to_emit in_p in_i at_buBlock)))'),
    ('Layout', '    (lt in_c (lit 0x41)', '    (lt in_c (lit 0x42)'),
    ('Ledger', '  lt in_p in_stop', '  lt in_stop in_p'),
    ('Lenses', '  lt (lit 0xc3c1) in_serial', '  lt (lit 0xc3c1) in_rec'),
    ('Loci', 'use_bcTape in_ctx in_pc (lit 0x5) (fun (v_t0 : V) =>', 'use_bcTape in_ctx in_pc (lit 0x1) (fun (v_t0 : V) =>'),
    ('Match', 'eq v_x1 v_y2', 'eq v_x1 v_x1'),
    ('Mount', '    (read64 in_tree (lit 0x0) (fun (v_i10', '    (read64 in_st (lit 0x0) (fun (v_i10'),
    ('Page', '  lt (lit 0x1) in_mode', '  eq (lit 0x1) in_mode'),
    ('Pieces', 'use_bgTape v_p0 in_t in_n', 'use_bgTape v_p0 in_n in_t'),
    ('Ports', '  lt in_kind (lit 0x1)', '  lt in_i (lit 0x1)'),
    ('Positions', '        (lt in_x (lit 0xffffffff80000000)', '        (lt in_x (lit 0xffffffff80000001)'),
    ('Rates', '  write8 in_p (lit 0x0) (lit 0xa)', '  write8 in_p (lit 0x0) (lit 0xd)'),
    ('Release', 'use_bindNumber v_out0 in_i (', 'use_bindNumber in_out in_i ('),
    ('Rules', 'read8 in_p (lit 0x1) (fun (v_x2 : V) =>', 'read8 in_p (lit 0x0) (fun (v_x2 : V) =>'),
    ('Sectors', '        (lt (lit 0x3) in_mode', '        (eq (lit 0x3) in_mode'),
    ('Sequence', '        (lt (lit 0x140) in_count', '        (eq (lit 0x140) in_count'),
    ('Sheet', '    (to_emit in_out in_index at_bsBound)', '    (to_emit in_out in_index at_bsRow)'),
    ('Shift', 'let v_v2 := shr in_v (lit 0x8);', 'let v_v2 := shr in_v (lit 0x4);'),
    ('Slice', '    (use_bslcLeaf in_p in_rows in_t in_i in_k', '    (use_bslcLeaf in_p in_rows in_t in_k in_i'),
    ('Sort', '    (lt (lit 0x140) in_part', '    (eq (lit 0x140) in_part'),
    ('Source', '      (eq in_p in_a', '      (eq in_p in_p'),
    ('Span', 'let v_n7 := sat in_limit in_name;', 'let v_n7 := sat in_name in_limit;'),
    ('Statement', 'use_bsEq in_x at_bsnBinary2 (fun', 'use_bsEq in_x at_bsnBinary3 (fun'),
    ('Surface', 'eq v_state1 (lit 0x0)', 'eq v_state1 (lit 0x1)'),
    ('Tid', '  lt (lit 0x1) in_mode', '  lt (lit 0x1) in_count'),
    ('Twin', 'use_bindNumber v_out20 in_i', 'use_bindNumber in_out in_i'),
    ('Witness', 'use_bindNumber v_out0 in_number (', 'use_bindNumber in_out in_number ('),
)

LAUNCH = (
    ('Bind', '=> lt (n 0x40000000) v7 (ret (n 0x0)) (ret\n', '=> lt (n 0x40000001) v7 (ret (n 0x0)) (ret\n'),
    ('Burst', 'lt (n 0x4000) v14', 'lt (n 0x4001) v14'),
    ('Console', 'lt v2 x1', 'lt x1 v2'),
    ('Pack', 'eq v17 (n 0x2e)', 'eq v17 (n 0x2f)'),
    # The plan and its proof both spell the capability guard. Anchor at the
    # plan terminator to mutate only the executable plan.
    ('PeerBoot', 'lt (n 0x10) y (ret (n 0x0))\n'
                 '      (eq y (n 0x1) (enter y) (c1 x1 (n 0xae03) (n 0x88) (n 0x0) (n 0x10) lpvPeerBootK3))))\n\n',
                 'lt (n 0x11) y (ret (n 0x0))\n'
                 '      (eq y (n 0x1) (enter y) (c1 x1 (n 0xae03) (n 0x88) (n 0x0) (n 0x10) lpvPeerBootK3))))\n\n'),
    ('Relay', 'lt (n 0x4000) v14', 'lt (n 0x4001) v14'),
    ('Rtc', 'eq v6 (n 0x2)', 'eq v6 (n 0x1)'),
    ('Run', 'lt v3 (n 0x1000)', 'lt v3 (n 0x1001)'),
    ('Seal', 'eq v10 (n 0x10000c)', 'eq v10 (n 0x100010)'),
    ('Stream', '(v2 : V) => write8 g1 (n 0x0) (n 0x0)', '(v2 : V) => write8 g1 (n 0x0) (n 0x1)'),
    ('Tree', 'lt (n 0xff) v8', 'lt (n 0x100) v8'),
    ('Vcpu', 'eq v72 (n 0x0)', 'eq v72 (n 0x1)'),
    ('Watch', 'eq v4 x1', 'eq v4 v4'),
)


EFI = (
    ('BtChecks', 'eq obj (lit 0xfffffffffffffff6) (', 'eq obj (lit 0xfffffffffffffff5) ('),
    ('BtPair', 'eq ok (lit 0x1) (\n    eq size', 'eq ok (lit 0x0) (\n    eq size'),
    ('BtStripe', '0x50) parse reject', '0x51) parse reject'),
    ('DiskBoot', 'lt size (lit 0x100000) bad', 'lt size (lit 0x80000) bad'),
    ('DiskRoster', 'lt (lit 0xc) count no (jump (plus h (lit 0x200)) count id', 'lt (lit 0xd) count no (jump (plus h (lit 0x200)) count id'),
    ('DiskTop', 'lt (lit 0xc) vcount (ret (lit 0x0))', 'lt (lit 0xd) vcount (ret (lit 0x0))'),
    ('EfiVideo', 'eq p z bad (eq (band p mask)', 'eq p z ok (eq (band p mask)'),
    ('NvController', 'lt full base bad', 'lt base full bad'),
    ('NvQueue', 'eq head dw (ret (lit 0x1)) fail', 'eq head phase (ret (lit 0x1)) fail'),
    ('RootDigest', 'eq x y (lt next stop', 'eq x x (lt next stop'),
    ('RootGpt', 'eq ok one (eq n z (ret one) again) bad', 'eq ok z (eq n z (ret one) again) bad'),
    ('ZBits', 'lt p end (read8 last', 'lt end p (read8 last'),
    ('ZContent', 'lt n (lit 0x20) (jwords', 'lt n (lit 0x10) (jwords'),
    ('ZEmit', 'lt (sat limit dst) n fail', 'lt n (sat limit dst) fail'),
    ('ZFrame', '(match at) bad))) bad))', '(match at) bad))) ok))'),
    ('ZFse', 'lt (lit 0x34) maxSymbol (ret', 'lt (lit 0x35) maxSymbol (ret'),
    ('ZLiterals', 'let reject := ret (lit 0x0);\n  lt p stop (', 'let reject := ret (lit 0x1);\n  lt p stop ('),
    ('ZSequences', 'let reject := ret (lit 0x0);\n  lt p stop (', 'let reject := ret (lit 0x1);\n  lt p stop ('),
    ('ZTables', 'lt stop p bad (', 'lt p stop bad ('),
    ('ZTree', 'lt p endp (', 'lt endp p ('),
)


def stage(source, directory):
    """Copy only the regular sibling modules needed by this proof."""
    target = directory / source.name
    if not target.exists():
        text = source.read_text()
        target.write_text(text)
        for module in re.findall(r'^import (\w+)', text, re.MULTILINE):
            sibling = source.with_name(module + '.form')
            if module == 'Words' and not sibling.exists():
                sibling = KERNEL / 'machine' / 'Words.form'
            stage(sibling, directory)
    return target


def check(path, phase, theorem):
    start = time.perf_counter()
    result = subprocess.run([FORM, '--check', path], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    elapsed = time.perf_counter() - start
    if phase == 'mutated':
        diagnostic = rf': declaration {re.escape(theorem)} failed type checking$'
        ok = result.returncode > 0 and re.search(diagnostic, result.stdout, re.MULTILINE)
    else:
        ok = result.returncode == 0
    if not ok:
        raise AssertionError(f'{path.name} {phase} ({theorem}), exit {result.returncode}:\n'
                             f'{result.stdout[:1200]}')
    return elapsed


def test_companion_contract():
    start = time.perf_counter()
    timings = []
    with tempfile.TemporaryDirectory() as tmp:
        for folder, pattern, prefix, cases in (
            ('machine', 'Bind{}Flow.form', 'bpv', BIND),
            ('tenant', 'LaunchCheck{}.form', 'lpv', LAUNCH),
            ('', '{}Plan.form', 'epv', EFI),
        ):
            directory = Path(tmp) / prefix
            directory.mkdir()
            for name, old, new in cases:
                stem = 'Nv' if name == 'NvController' else name
                source = KERNEL / folder / pattern.format(stem)
                path = stage(source, directory)
                text = source.read_text()
                if text.count(old) != 1:
                    raise AssertionError(f'{source.name}: expected one match for {old!r}')
                for phase, plan in [('pristine', text), ('mutated', text.replace(old, new)),
                                    ('restored', text)]:
                    path.write_text(plan)
                    timings.append((check(path, phase, prefix + name), path.name, phase))
    slowest, file, phase = max(timings)
    print(f'{len(BIND)} Bind + {len(LAUNCH)} Launch + {len(EFI)} EFI = {len(timings)//3} named rejections, '
          f'pristine and restored accepted ({len(timings)} checks in {time.perf_counter()-start:.3f}s). '
          f'Slowest: {file} {phase} {slowest:.3f}s')


if __name__ == '__main__':
    test_companion_contract()
