"""Source-to-machine regression on a real private link. Never run a mutation."""
from dataclasses import replace
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
try:
    from browser import build, lowering_proof, machine_proof as machine, native, proof_slice
finally:
    sys.path.pop(0)


class LoweringProofTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        cls.source = cls.work / 'form'
        cls.pin = (build.HERE / 'profile.pin').read_text()
        exe = cls.work / build.BINARY.name
        build.link(cls.work, exe)
        image = exe.read_bytes()
        program = native.check(image, cls.source, cls.pin)
        cls.procs = machine.procedures(image, program, cls.work / 'assembly', cls.pin)
        cls.proofs = cls.work / 'proofs'
        cls.proofs.mkdir()
        machine.stage(cls.proofs, cls.source)

    def test_checked_lowerings(self):
        lowering_proof.check(self.proofs, self.source, self.pin, self.procs)

    def check_rectangle(self, source, pin, procs):
        # Isolate the real failing root in the negative tests. The normal
        # positive run above must always execute all semantic jobs.
        profile = lowering_proof._stage(self.proofs, source, pin)
        _, fill = lowering_proof._fill_image(self.proofs, procs)
        lowering_proof._pointer_image(self.proofs, procs)
        lowering_proof._rectangle(self.proofs, source, profile, fill)

    def check_changed_term(self, module, goal, old, new, *, entry=None, occurrences=1):
        # Reapprove the altered proof fixture, so rejection must be a real
        # type error, not just a mismatching closure or missing receipt.
        # Different false claims can be rejected at the same theorem.
        source = self.work / (self._testMethodName + '-' + goal)
        shutil.copytree(self.source, source)
        path = source / (module + '.form')
        text = path.read_text()
        self.assertEqual(text.count(old), occurrences)
        path.write_text(text.replace(old, new))
        digest = sha256()
        for path in lowering_proof._libraries(source):
            digest.update(path.name.encode('ascii') + b'\0' + path.read_bytes() + b'\0')
        pin = self.repin(source, (source / 'Profile.form').read_bytes())
        with patch.object(lowering_proof, 'PIN', digest.hexdigest()), \
                self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
            if entry == 'CanvasCalled':
                lowering_proof._stage(self.proofs, source, pin)
                lowering_proof._paint_image(self.proofs, self.procs)
                lowering_proof._canvas_images(self.proofs, self.procs)
                lowering_proof._linked(self.proofs, entry, ('paintCalledCanvas',))
            elif entry in ('LiftAgreement', 'LiftResident', 'LiftLinked', 'LiftBegin', 'LiftFrom'):
                profile = self.stage_pair(source, pin)
                lowering_proof._paint_image(self.proofs, self.procs)
                if entry == 'LiftLinked':
                    lowering_proof._canvas_images(self.proofs, self.procs)
                job = {'LiftAgreement': 'FillCallerRun', 'LiftResident': 'FillPlacementRun',
                       'LiftLinked': 'WhitePlacement', 'LiftBegin': 'WhiteStart', 'LiftFrom': 'WhiteFinish'}[entry]
                rows = lowering_proof._raster_rows(source, profile)
                lowering_proof._projected(self.proofs, job, entry, rows, ())
            elif entry in ('ClearWhite', 'ClearFrom', 'ClearReturn'):
                profile = self.stage_pair(source, pin)
                lowering_proof._paint_image(self.proofs, self.procs)
                rows = lowering_proof._raster_rows(source, profile)
                lowering_proof._projected(self.proofs, 'Viewport', entry, rows, ())
            elif entry == 'ClearHead':
                profile = lowering_proof._stage(self.proofs, source, pin)
                self.stage_search(source, self.procs)
                rows = lowering_proof._paint_rows(source, profile)
                lowering_proof._projected(self.proofs, 'ViewportSource', entry, rows, ())
            elif entry == 'TagLoaded':
                profile = lowering_proof._stage(self.proofs, source, pin)
                self.stage_search(source, self.procs)
                lowering_proof._search(self.proofs, source, profile)
            elif entry == 'NameLoaded':
                profile = lowering_proof._stage(self.proofs, source, pin)
                lowering_proof._names(self.proofs, source, profile, self.procs)
            elif entry == 'DrawResident':
                lowering_proof._stage(self.proofs, source, pin)
                lowering_proof._paint_image(self.proofs, self.procs)
                lowering_proof._draw_images(self.proofs, self.procs)
                lowering_proof._linked(self.proofs, entry, ('drawPairResident',))
            elif entry in ('CanvasActive', 'DrawFirst'):
                profile = lowering_proof._stage(self.proofs, source, pin)
                rows = lowering_proof._paint_rows(source, profile)
                job, claim = (('FirstDraw', 'paintCalledDraw') if entry == 'DrawFirst'
                              else ('CanvasCalls', 'paintCanvasAgreement'))
                lowering_proof._projected(self.proofs, job, entry, rows, (claim,))
            elif module.startswith('Paint'):
                profile = lowering_proof._stage(self.proofs, source, pin)
                lowering_proof._paint(self.proofs, source, profile, self.procs)
            elif module.startswith('Clip'):
                profile = self.stage_pair(source, pin)
                lowering_proof._entry_fill(self.proofs, source, profile)
            elif module.startswith('Pair'):
                profile = self.stage_pair(source, pin)
                lowering_proof._called_fill(self.proofs, source, profile)
            elif module.startswith('Pointer'):
                self.check_pointer(source, pin, self.procs)
            elif module == 'OverlayPublish':
                profile, _ = self.stage_tail(source, pin, self.procs)
                lowering_proof._idle_tail(self.proofs, source, profile)
            elif module.startswith('Overlay'):
                self.check_overlay(source, pin, self.procs)
            elif module.startswith('Fill'):
                self.check_rectangle(source, pin, self.procs)
            else:
                lowering_proof.check(self.proofs, source, pin, self.procs)

    def test_store_width(self):
        self.check_changed_term('PixelRam', 'pxColor', 'srStore m a four c', 'srStore m a two c')

    def test_channel_order(self):
        self.check_changed_term('PixelRam', 'pxBGR0', 'Eq Nat (out p) b', 'Eq Nat (out p) r')

    def test_pixel_address(self):
        self.check_changed_term('Lowering', 'blObservedPixel',
                                'srLoad (gdRam final) p four', 'srLoad (gdRam final) (succ p) four')

    def test_saved_slot_range(self):
        self.check_changed_term('LoadedSteps', 'blSavedTail',
                                'SrOutside (add a i) b four', 'SrOutside (add a i) b three')

    def test_resume_pc(self):
        self.check_changed_term('PublishCaller', 'blResume',
                                '(blAtSite tail next (upd r seven', '(blAtSite tail (succ next) (upd r seven')

    def changed_operand(self, name, j, old, new):
        # All selected instructions end in a displacement or immediate.
        # Change both the assembly witness and the corresponding RX bytes.
        i = next(i for i, p in enumerate(self.procs) if p.name == name)
        caller = self.procs[i]
        code, data = caller.code.copy(), bytearray(caller.data)
        end = sum(s.size for s in code[:j + 1])
        width = len(code[j].digits)
        before = old.to_bytes(width, 'little')
        after = new.to_bytes(width, 'little')
        self.assertEqual((code[j].digits, data[end-width:end]), (before, before))
        code[j] = replace(code[j], digits=after)
        data[end-width:end] = after
        wrong = self.procs.copy()
        wrong[i] = replace(caller, code=code, data=bytes(data))
        return wrong

    def test_raster_loaded_slots(self):
        for j, old, new, goal in (
                (5, 0xf0, 0xf8, 'rpLoaded5'), (11, 0x56, 0x55, 'rgEncoding'),
                (13, 0x98, 0xa0, 'raLayout'), (17, 0xd8, 0xe0, 'raLayout'),
                (26, 0xf8, 0xe8, 'rsLoaded26'), (27, 0xf0, 0xd8, 'rsLoaded27'),
                (30, 0xe8, 0xd8, 'rsLoaded30'), (33, 0, 1, 'rzLoaded33')):
            with self.subTest(site=j):
                wrong = self.changed_operand('rfRaster', j, old, new)
                machine.verify(lowering_proof._pair(self.proofs, wrong))
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof.check(self.proofs, self.source, self.pin, wrong)

    def test_raster_guard(self):
        self.check_changed_term('RasterGuard', 'rgBranch',
                                'pick Nat (beq v zero) ib21 ib0c', 'pick Nat (beq v one) ib21 ib0c')

    def stage_pair(self, source, pin):
        profile = lowering_proof._stage(self.proofs, source, pin)
        lowering_proof._fill_image(self.proofs, self.procs)
        lowering_proof._pointer_image(self.proofs, self.procs)
        return profile

    def test_pair_projection(self):
        self.stage_pair(self.source, self.pin)
        for entry, pin in (('PairBoth', 'PIN'), ('ClipFull', 'ENTRY_PIN')):
            with self.subTest(entry=entry):
                self.check_projection(entry, pin)

    def check_projection(self, entry, pin):
        work = self.proofs
        original = build.proof_sources.resolve(work, entry)[1]
        library = build.proof_sources.resolve(work, 'Machine')[1]
        with tempfile.TemporaryDirectory(dir=self.work) as tmp:
            dest = Path(tmp)
            proof_slice.stage(work, entry, dest)
            projected = build.proof_sources.resolve(dest, entry)[1]
            self.assertEqual(original.keys(), projected.keys())
            self.assertEqual(original, build.proof_sources.resolve(work, entry)[1])
            self.assertNotEqual(original, projected)
            # Independently compare original declaration spans in order.
            # Neither quotation, proof root nor Machine itself may change.
            for name, text in original.items():
                reduced = projected[name]
                if name not in library or name in proof_slice.WHOLE:
                    self.assertEqual(text, reduced, name)
                    continue
                before = re.split(rb'(?m)(?=^(?:def|theorem) )', text)
                after = re.split(rb'(?m)(?=^(?:def|theorem) )', reduced)
                self.assertEqual(before[0], after[0], name)
                spans = iter(before[1:])
                for block in after[1:]:
                    self.assertIn(block, spans, name)
                live = set(after[1:])
                for block in before[1:]:
                    if b'%type' in block:
                        keep = block in live
                    elif b'%ctor' in block:
                        self.assertEqual(block in live, keep, name)
            with patch.object(proof_slice, pin, '0' * 64), \
                    self.assertRaisesRegex(ValueError, 'projection differs'):
                proof_slice.stage(work, entry, dest)

    def test_paint_projection(self):
        lowering_proof._stage(self.proofs, self.source, self.pin)
        lowering_proof._paint_image(self.proofs, self.procs)
        self.check_projection('PaintAgreement', 'ARGUMENT_PIN')
        self.check_projection('PaintDispatch', 'DISPATCH_PIN')

    def test_paint_inventory(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        bodies, contracts, claims = lowering_proof._paint_rows(self.source, profile)
        self.assertTrue(bodies.startswith(b'string bpBody "body"\nstring bpHtml "html"\n'))
        self.assertEqual((contracts.count(b'\ncut '), len(claims), len(set(claims))), (46, 154, 154))
        # Independently recover reachability in approved order, including
        # inactive callees. Do not rederive any flow from the implementation.
        rows = [row.split() for row in profile.splitlines() if row.startswith(b'proc ')]
        edges = {row[1]: row[4:] for row in rows}
        used, pending = set(), [b'brPaint']
        while pending:
            name = pending.pop()
            if name not in used:
                used.add(name)
                pending.extend(edges[name])
        self.assertEqual(len(used), 31)
        self.assertEqual(re.findall(rb'(?m)^proc (\w+) ', bodies), [row[1] for row in rows if row[1] in used])
        for before, after in ((b'flow brCanvas bpHtml bpBody', b'flow brCanvas bpBody bpHtml'),
                              (b'cut brPaint skip ', b'cut brPaint loop '),
                              (b'cut brPaintRun control ', b'cut brPaintRun active ')):
            with self.subTest(row=before), self.assertRaisesRegex(ValueError, 'source obligations'):
                lowering_proof._paint_rows(self.source, profile.replace(before, after))
        with self.assertRaisesRegex(ValueError, 'missing or repeated brPaint'):
            lowering_proof._paint_image(self.proofs, [p for p in self.procs if p.name != 'brPaint'])

    def test_paint_loaded_operands(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        # Change both operands and RX. Wrong Doc field, argument, skip,
        # cursor reload, stride, signed backedge and RET value still encode.
        for j, old, new in ((5, 0x58, 0x68), (29, 0xe0, 0xd8), (43, 0x35, 0x30), (56, 0xf0, 0xf8),
                            (59, 64, 32), (68, 0xffffff73, 0xffffff77), (76, 1, 0)):
            with self.subTest(site=j):
                wrong = self.changed_operand('brPaint', j, old, new)
                machine.verify(lowering_proof._paint_image(self.proofs, wrong))
                with self.assertRaisesRegex(ValueError, 'declaration ptLayout failed type checking'):
                    lowering_proof._paint(self.proofs, self.source, profile, wrong)

    def paint_variant(self, label, proc, prefix, old, new, before, after, *, module=b'Paint'):
        source = self.work / label
        shutil.copytree(self.source, source)
        path = source / (module.decode('ascii') + '.form')
        text = path.read_bytes()
        body, = re.findall(rb'(?ms)^proc ' + proc + rb' .*?^end\n', text)
        self.assertEqual(body.count(old), 1)
        path.write_bytes(text.replace(body, body.replace(old, new)))
        profile = (source / 'Profile.form').read_bytes()
        row, = [line for line in profile.splitlines() if line.startswith(prefix)]
        self.assertEqual(row.count(before), 1)
        pin = self.repin(source, profile.replace(row, row.replace(before, after)), module)
        return source, lowering_proof._stage(self.proofs, source, pin)

    def test_canvas_projection_and_interval(self):
        lowering_proof._stage(self.proofs, self.source, self.pin)
        lowering_proof._paint_image(self.proofs, self.procs)
        lowering_proof._canvas_images(self.proofs, self.procs)
        self.check_projection('CanvasLoaded', 'CANVAS_PIN')
        self.check_projection('CanvasActive', 'ACTIVE_PIN')
        self.check_projection('CanvasCalled', 'CALLED_PIN')
        i = next(i for i, p in enumerate(self.procs) if p.name == 'brBand')
        swapped = self.procs.copy()
        swapped[i], swapped[i+1] = swapped[i+1], swapped[i]
        for group in (swapped, self.procs[:i] + self.procs[i+1:], self.procs[:i] + self.procs[i-1:]):
            with self.subTest(count=len(group)), self.assertRaisesRegex(ValueError, 'contiguous brCanvas'):
                lowering_proof._canvas_images(self.proofs, group)

    def test_canvas_operands(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        rows = lowering_proof._paint_rows(self.source, profile)
        # Doc_count, JE to found instead of white, RIP-relative string,
        # brEq, the signed loop edge, then the returned color itself.
        for j, old, new, goal in ((8, 16, 72, 'vcLayout'), (13, 174, 183, 'vcLayout'),
                                  (17, 0x24bba, 0x24bbb, 'vcHtmlField'), (21, 0xffff73a3, 0xffff73a4, 'vcEqField'),
                                  (54, 0xffffff3e, 0xffffff42, 'vcLayout'), (55, 0xffffff, 0xfffffe, 'vcWhiteField')):
            with self.subTest(site=j):
                wrong = self.changed_operand('brCanvas', j, old, new)
                canvas, _ = lowering_proof._canvas_images(self.proofs, wrong)
                machine.verify(canvas)
                with tempfile.TemporaryDirectory(dir=self.work) as tmp:
                    target = Path(tmp)
                    proof_slice.stage(self.proofs, 'CanvasLoaded', target)
                    with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                        lowering_proof._replay(target, 'CanvasEntry', 'CanvasLoaded', rows, canvas[1])

    def test_canvas_caller_displacement(self):
        lowering_proof._stage(self.proofs, self.source, self.pin)
        wrong = self.changed_operand('brPaint', 24, 0xffffef24, 0xffffef25)
        paint = lowering_proof._paint_image(self.proofs, wrong)
        _, span = lowering_proof._canvas_images(self.proofs, wrong)
        machine.verify(paint)
        machine.verify(span)
        with self.assertRaisesRegex(ValueError, 'declaration ptView failed type checking'):
            lowering_proof._linked(self.proofs, 'CanvasCalled', ('paintCalledCanvas',))

    def test_canvas_matching_wrong_source(self):
        cases = (
            ('veEntry', b'flow brCanvas ', b'n = load64 d Doc_count', b'n = load64 d Doc_width', b'0x10', b'0x48'),
            ('veInspect', b'cut brCanvas loop ', b'return 0xffffff', b'return 0xfffffe', b'0xffffff', b'0xfffffe'),
            ('veInspect', b'cut brCanvas loop ', b'node Node_name', b'node Node_fill',
             b'read64 x1 (n 0x0)', b'read64 x1 (n 0x58)'),
            ('veInspect', b'cut brCanvas loop ', b'bpHtml\nok = call brEq tag key', b'bpHtml\nok = call brEq key tag',
             b'c1 v4 g1', b'c1 g1 v4'))
        for i, (goal, *changes) in enumerate(cases):
            with self.subTest(case=i):
                source, approved = self.paint_variant('canvas' + str(i), b'brCanvas', *changes)
                rows = lowering_proof._paint_rows(source, approved)
                lowering_proof._replay(self.proofs, 'Control', 'PaintInvoke', rows, ('tqPrefix',))
                with tempfile.TemporaryDirectory(dir=self.work) as tmp:
                    target = Path(tmp)
                    proof_slice.stage(self.proofs, 'CanvasActive', target)
                    with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                        lowering_proof._replay(target, 'CanvasCalls', 'CanvasActive', rows, ('vyConnect',))

    def test_canvas_intervening_width(self):
        self.check_changed_term('CanvasWidth', 'vxW4', 'vxI4)) (encDigit ib20', 'vxI4)) (encDigit ib21',
                                entry='CanvasCalled')

    def test_canvas_physical_link(self):
        self.check_changed_term('CanvasBridge', 'vwLink', 'VdLink (cons k chain)', 'VdLink (cons (succ k) chain)',
                                entry='CanvasCalled')

    def test_canvas_continuation(self):
        self.check_changed_term('CanvasActive', 'vyResume', 'And (Eq SpMap out m) (k v out)',
                                'And (Eq SpMap out m) (k (succ v) out)', entry='CanvasActive')

    def test_draw_projection_and_interval(self):
        lowering_proof._stage(self.proofs, self.source, self.pin)
        lowering_proof._paint_image(self.proofs, self.procs)
        lowering_proof._draw_images(self.proofs, self.procs)
        self.check_projection('DrawLoaded', 'DRAW_PIN')
        self.check_projection('DrawFirst', 'FIRST_PIN')
        self.check_projection('DrawResident', 'DRAW_PAIR_PIN')
        with self.assertRaisesRegex(ValueError, 'missing or repeated brPaintRun'):
            lowering_proof._draw_images(self.proofs, [p for p in self.procs if p.name != 'brPaintRun'])

    def test_draw_operands(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        rows = lowering_proof._paint_rows(self.source, profile)
        # Draw_w, JE to LEAVE instead of MOV, Node_link, Doc_hover, brLink, done.
        for j, old, new in ((6, 32, 40), (11, 0x25b, 0x262), (19, 64, 72),
                            (22, 136, 128), (25, 0x538, 0x539), (153, 0, 1)):
            with self.subTest(site=j):
                wrong = self.changed_operand('brPaintRun', j, old, new)
                draw, _ = lowering_proof._draw_images(self.proofs, wrong)
                machine.verify(draw)
                goal = 'rhDoneField' if j == 153 else 'rhHeadView'
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof._projected(self.proofs, 'DrawEntryRun', 'DrawLoaded', rows, draw[1])

    def test_draw_matching_wrong_source(self):
        flow = b'flow brPaintRun '
        cases = (
            (flow, b'if disp == 0 goto done', b'if disp == 1 goto done',
             b'eq v0 (n 0x0) j5', b'eq v0 (n 0x1) j5'),
            (flow, b'hover = call brLink hover', b'hover = call brLink node', b'c1 v5 ', b'c1 v2 '),
            (b'cut brPaintRun done ', b'done:\nreturn 0', b'done:\nreturn 1', b'ret (n 0x0)', b'ret (n 0x1)'),
            (flow, b'kind = load64 r Draw_kind\nlink = load64 node Node_link',
             b'link = load64 node Node_link\nkind = load64 r Draw_kind',
             b'read64 x2 (n 0x0) (fun(v3:V)=> read64 v2 (n 0x40) (fun(v4:V)=>',
             b'read64 v2 (n 0x40) (fun(v4:V)=> read64 x2 (n 0x0) (fun(v3:V)=>'))
        for i, changes in enumerate(cases):
            with self.subTest(case=i):
                source, approved = self.paint_variant('draw' + str(i), b'brPaintRun', *changes)
                rows = lowering_proof._paint_rows(source, approved)
                lowering_proof._replay(self.proofs, 'Control', 'PaintInvoke', rows, ('tqPrefix',))
                with self.assertRaisesRegex(ValueError, 'declaration rjBody failed type checking'):
                    lowering_proof._projected(self.proofs, 'FirstDraw', 'DrawFirst', rows, ('paintCalledDraw',))

    def test_draw_push_overlap(self):
        self.check_changed_term('DrawMemory', 'rsRead', 'push : BlApart addr (swSub sp eight)',
                                'push : BlApart addr sp', entry='DrawFirst')

    def test_draw_nested_address(self):
        self.check_changed_term('DrawMemory', 'rsLink', 'link : RsField fp sp (swAdd (rjNode m p) ib40)',
                                'link : RsField fp sp (swAdd p ib40)', entry='DrawFirst')

    def test_draw_landing(self):
        self.check_changed_term('DrawLanding', 'rsMagnitude', 'Eq Nat (encMagnitude ib8a ibfc',
                                'Eq Nat (encMagnitude ib8b ibfc', entry='DrawResident')

    def test_draw_call_duration(self):
        self.check_changed_term('DrawBody', 'rlHistory', 'BlAfter step post (add (succ n) cost) start :=',
                                'BlAfter step post (add n cost) start :=', entry='DrawFirst')

    def test_draw_return_register(self):
        self.check_changed_term('DrawEmpty', 'riEmpty', 'rax : Eq Nat (riResult r m zero) zero',
                                'rax : Eq Nat (riResult r m zero) one', entry='DrawFirst')

    def stage_search(self, source, procs):
        # Match production staging. Shared IP lemmas use the Paint quotation.
        lowering_proof._paint_image(self.proofs, procs)
        lowering_proof._name_image(self.proofs, procs)
        lowering_proof._canvas_images(self.proofs, procs)
        lowering_proof._tag_literals(self.proofs, source)

    def test_search_projection(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        self.stage_search(self.source, self.procs)
        self.check_projection('TagLoaded', 'SEARCH_PIN')
        _, rows, claims = lowering_proof._caller_rows(self.source, profile, lowering_proof.SEARCH)
        self.assertEqual(re.findall(rb'(?m)^proc (\w+)', rows), [b'brFold', b'brCompare', b'brEq', b'brCanvas'])
        self.assertEqual(len(claims), 18)

    def test_search_operands(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        self.stage_search(self.source, self.procs)
        # Keep each assembly and its RX in agreement. Reject the second
        # key, second CALL, Node_fill, inclusive ceiling and slot stride.
        for j, old, new, goal in ((27, 0x24b89, 0x24b8a, 'vcBodyField'),
                                  (31, 0xffff7377, 0xffff7378, 'vcSecondField'),
                                  (38, 88, 80, 'vcLayout'), (41, 0xffffff, 0xfffffe, 'vcLimitField'),
                                  (45, 512, 256, 'vcLayout')):
            with self.subTest(site=j):
                wrong = self.changed_operand('brCanvas', j, old, new)
                canvas, _ = lowering_proof._canvas_images(self.proofs, wrong)
                machine.verify(canvas)
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof._search(self.proofs, self.source, profile)

    def test_search_matching_wrong_source(self):
        cases = (
            ('wgsInspect', b'cut brCanvas loop ', b'bpBody\nok = call brEq tag key',
             b'bpBody\nok = call brEq key tag', b'c1 v4 g2', b'c1 g2 v4'),
            ('wgsInspectTest', b'cut brCanvas test ', b'fill <= 0xffffff', b'fill <= 0xfffffe',
             b'lt (n 0xffffff) v12', b'lt (n 0xfffffe) v12'),
            ('wgsInspectTest', b'cut brCanvas test ', b'fill = load64 node Node_fill',
             b'fill = load64 node Node_name', b'read64 x1 (n 0x58)', b'read64 x1 (n 0x0)'))
        for i, (goal, *changes) in enumerate(cases):
            with self.subTest(case=i):
                source, approved = self.paint_variant('search' + str(i), b'brCanvas', *changes)
                rows = lowering_proof._caller_rows(source, approved, lowering_proof.SEARCH)
                # The changed program still passes the matching source and flow approval.
                lowering_proof._replay(self.proofs, 'Control', 'PaintHandlers', rows, ('PaintPost',))
                self.stage_search(source, self.procs)
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof._search(self.proofs, source, approved)

    def test_search_literals(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        rows = lowering_proof._caller_rows(self.source, profile, lowering_proof.SEARCH)
        self.stage_search(self.source, self.procs)
        job = self.proofs / 'JobTagKeys.form'
        text = job.read_text()
        for goal, old, new in (('wxHtmlBytes', 'ic68', 'ic69'), ('wxBodyBytes', 'ic79 (ic00', 'ic79 (ic01')):
            with self.subTest(goal=goal):
                self.assertEqual(text.count(old), 1)
                job.write_text(text.replace(old, new))
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof._projected(self.proofs, 'CanvasSearch', 'TagLoaded', rows, ())

    def test_search_nested_link(self):
        self.check_changed_term('TagCall', 'wjCall', 'brRead u top ret bound',
                                'brRead u top (ip ib42) inner', entry='TagLoaded')

    def test_search_original_byte(self):
        self.check_changed_term('TagKeep', 'wjRead', '(frame : WiFrame fp m u) (ret p : Nat)',
                                '(frame : WiFrame fp u u) (ret p : Nat)', entry='TagLoaded')

    def test_search_inclusive(self):
        self.check_changed_term('TagColor', 'wpColorTable', 'leb (srLoad m (swAdd p ib58) eight) rgb',
                                'leb (succ (srLoad m (swAdd p ib58) eight)) rgb', entry='TagLoaded')

    def test_search_found_return(self):
        self.check_changed_term('TagRet', 'wpFoundTable', 'let r := upd a zero v;',
                                'let r := upd a one v;', entry='TagLoaded')

    def test_search_saved_ip(self):
        self.check_changed_term('TagLeave', 'wpReturn', 'ip raw env yes (beq_complete (ip next) actual',
                                'ip raw env no (beq_complete (ip next) actual', entry='TagLoaded')

    def test_search_duration(self):
        self.check_changed_term('TagApply', 'wsApply', 'rtJoin step (wqCall i) k',
                                'rtJoin step (vsSteps i) k', entry='TagLoaded')

    def test_search_count(self):
        self.check_changed_term('TagMeaning', 'wrLoop', 'next q b m', 'next q (succ b) m', entry='TagLoaded')

    def test_name_projection_and_interval(self):
        lowering_proof._stage(self.proofs, self.source, self.pin)
        lowering_proof._name_image(self.proofs, self.procs)
        self.check_projection('NameLoaded', 'NAME_PIN')
        with self.assertRaisesRegex(ValueError, 'contiguous brCompare'):
            lowering_proof._name_image(self.proofs, [p for p in self.procs if p.name != 'brEq'])

    def test_name_operands(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        rows = lowering_proof._paint_rows(self.source, profile)
        # The standalone machine proof still accepts a coherent quote. The
        # loaded theorem must reject a different guard, byte, jump or CALL.
        cases = (('brCompare', 9, 169, 178), ('brCompare', 17, 0xf0, 0xf8),
                 ('brCompare', 23, 0x37, 0x39), ('brCompare', 29, 0xffffff42, 0xffffff43),
                 ('brCompare', 47, 1, 2), ('brCompare', 50, 0xffffff6b, 0xffffff6f),
                 ('brEq', 7, 0, 1), ('brEq', 8, 0xfffffef9, 0xfffffefa))
        for proc, j, old, new in cases:
            with self.subTest(proc=proc, site=j):
                wrong = self.changed_operand(proc, j, old, new)
                image = lowering_proof._name_image(self.proofs, wrong)
                machine.verify(image)
                with self.assertRaisesRegex(ValueError, 'declaration vnLayout failed type checking'):
                    lowering_proof._projected(self.proofs, 'CompareNames', 'NameLoaded', rows, image[1])

    def test_name_matching_wrong_source(self):
        cases = (
            ('vnsCalled', b'brEq', b'flow brEq ', b'call brCompare a b 0', b'call brCompare a b 1',
             b'(n 0x0)', b'(n 0x1)'),
            ('vnsCalled', b'brEq', b'flow brEq ', b'return ok', b'return 0',
             b' ret', b' (fun(v0:V)=> ret (n 0x0))'),
            ('vnsCycle', b'brCompare', b'cut brCompare next ', b'x = load8 a', b'x = load16 a',
             b'read8 x1', b'read16 x1'),
            ('vnsCycle', b'brCompare', b'cut brCompare same ', b'b = b + 1', b'b = b + 2',
             b'plus x2 (n 0x1)', b'plus x2 (n 0x2)'))
        for i, (goal, *changes) in enumerate(cases):
            with self.subTest(case=i):
                source, approved = self.paint_variant('names' + str(i), *changes, module=b'Core')
                rows = lowering_proof._paint_rows(source, approved)
                lowering_proof._replay(self.proofs, 'Control', 'PaintInvoke', rows, ('tqPrefix',))
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof._names(self.proofs, source, approved, self.procs)

    def test_name_original_byte(self):
        self.check_changed_term('NameInvoke', 'vmRead', '(vnByte (vsMem r m ret) p) (vnByte m p)',
                                '(vnByte (vsMem r m ret) p) (vnByte m (vnNext p))', entry='NameLoaded')

    def test_name_outer_return(self):
        self.check_changed_term('NameReturn', 'viRet', 'spconfig ib45 nil', 'spconfig ib44 nil', entry='NameLoaded')

    def test_name_push_link(self):
        self.check_changed_term('NameInvoke', 'vsCall', 'let end := blAtSite (cons ib42 chain)',
                                'let end := blAtSite (cons ib41 chain)', entry='NameLoaded')

    def test_name_loop_duration(self):
        self.check_changed_term('NameScan', 'vnLoop', '=> add n ib17', '=> add n ib18', entry='NameLoaded')

    def test_name_whole_duration(self):
        self.check_changed_term('NameScan', 'vsRun', ':= add (add four n) ib09', ':= add (add four n) ib08',
                                entry='NameLoaded')

    def test_paint_matching_wrong_source(self):
        # Each reapproved program still matches its own flow, but must no
        # longer prove the original resumable entry, skip, call or return.
        cases = (
            ('tqPrefix', b'flow brPaint ', b'top width height color', b'top height width color',
             b'v4 v2 v3 v6', b'v4 v3 v2 v6'),
            ('pwStep', b'cut brPaint skip ', b'n = n - 1', b'n = n - 2', b'sat x3 (n 0x1)', b'sat x3 (n 0x2)'),
            ('tsHere', b'cut brPaint loop ', b'call brPaintRun d r', b'call brPaintRun d d', b'c3 x1 x2', b'c3 x1 x1'),
            ('paintBody', b'cut brPaint loop ', b'fail:\nreturn 0', b'fail:\nreturn 1',
             b'(ret (n 0x0))', b'(ret (n 0x1))'))
        for goal, prefix, old, new, before, after in cases:
            with self.subTest(goal=goal):
                source, approved = self.paint_variant(goal, b'brPaint', prefix, old, new, before, after)
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof._paint(self.proofs, source, approved, self.procs)

    def test_paint_culled_duration(self):
        self.check_changed_term('PaintVisit', 'tnReturnCost', ':= tnCost ib0e', ':= tnCost ib0d')

    def test_paint_visible_duration(self):
        self.check_changed_term('PaintVisit', 'tlCallCost', ':= tnCost ib18', ':= tnCost ib17')

    def test_paint_visible_cursor(self):
        self.check_changed_term('PaintVisible', 'tlArgs', 'Eq Nat (a three) p ->', 'Eq Nat (a three) d ->')

    def test_paint_observes_returned_ram(self):
        self.check_changed_term('PaintStop', 'tmReturned', 'let out := gdRam z;\n  forall', 'let out := m;\n  forall')

    def test_clear_projections(self):
        self.stage_pair(self.source, self.pin)
        self.stage_search(self.source, self.procs)
        for entry, pin in (('ClearHead', 'CLEAR_SOURCE_PIN'), ('ClearWhite', 'WHITE_START_PIN'),
                           ('ClearFrom', 'CLEAR_RUN_PIN'), ('ClearReturn', 'CLEAR_END_PIN')):
            with self.subTest(entry=entry):
                self.check_projection(entry, pin)

    def test_clear_matching_wrong_source(self):
        cases = (
            (b'color = call brCanvas d', b'color = call brCanvas r', b'c1 x1 (fun(v6:V)', b'c1 v0 (fun(v6:V)'),
            (b'height color', b'height width', b'v4 v2 v3 v6', b'v4 v2 v3 v2'),
            (b'bottom = top + height', b'bottom = top + width', b'plus v4 v3', b'plus v4 v2'))
        for i, changes in enumerate(cases):
            with self.subTest(case=i):
                source, approved = self.paint_variant('clear' + str(i), b'brPaint', b'flow brPaint ', *changes)
                rows = lowering_proof._paint_rows(source, approved)
                lowering_proof._replay(self.proofs, 'Control', 'PaintHandlers', rows, ('PaintPost',))
                self.stage_search(source, self.procs)
                with self.assertRaisesRegex(ValueError, 'declaration tqPrefix failed type checking'):
                    lowering_proof._projected(self.proofs, 'ViewportSource', 'ClearHead', rows, ())

    def test_clear_source_pitch(self):
        self.check_changed_term('ClearInvoke', 'uySource', '(mul four (puWidth d m)) (puHeight d m) (puPixels d m) m)) :',
                                '(mul four (puHeight d m)) (puHeight d m) (puPixels d m) m)) :', entry='ClearHead')

    def test_clear_stale_source(self):
        self.check_changed_term('ClearReflect', 'uyContinue', '(tqBottom d m) out) :',
                                '(tqBottom d m) m) :', entry='ClearHead')

    def test_clear_changed_canvas_map(self):
        self.check_changed_term('ClearReflect', 'uyCanvas', '(resume : k c m)',
                                '(resume : k c (upd m d c))', entry='ClearHead')

    def test_clear_geometry(self):
        self.check_changed_term('ClearBegin', 'yhShape', '(TuArgs_y r m v a args)',
                                '(TuArgs_x r m v a args)', entry='ClearWhite')

    def test_clear_prefix_frame(self):
        self.check_changed_term('ClearBegin', 'yhWhiteFrame', 'YhOutside r ib18 q)',
                                'YhOutside r ib10 q)', entry='ClearWhite')

    def test_clear_degenerate(self):
        self.check_changed_term('ClearDegenerate', 'yiShort', 'YhFinal stack a u world w zero p c end :=',
                                'YhFinal stack a u world w one p c end :=', entry='ClearFrom')

    def test_clear_duration(self):
        self.check_changed_term('ClearFrom', 'paintClearFrom', 'blQuiet env) ticks start',
                                'blQuiet env) (succ ticks) start', entry='ClearFrom')

    def test_clear_pixels(self):
        self.check_changed_term('ClearReturn', 'paintClearReturn', '(tuHeight r m) c (gdRam end)',
                                '(tuHeight r m) c m', entry='ClearReturn')

    def test_clear_original_ram(self):
        self.check_changed_term('ClearOriginal', 'yhGridAt', 'fvPoint c w pitch q h p u m (old q before)',
                                'fvPoint c w pitch q h p u u (refl Nat (u q))', entry='ClearReturn')

    def test_clear_homes(self):
        self.check_changed_term('ClearReturn', 'paintClearReturn', '(swSub (tzBase r) (mul i eight))',
                                '(swSub (tzBase r) (mul i four))', entry='ClearReturn')

    def test_clear_return_site(self):
        self.check_changed_term('ClearReturn', 'yhResume', 'let next := add base ib21;',
                                'let next := add base ib20;', entry='ClearReturn')

    def test_lift_projections(self):
        self.stage_pair(self.source, self.pin)
        lowering_proof._paint_image(self.proofs, self.procs)
        lowering_proof._canvas_images(self.proofs, self.procs)
        lowering_proof._fill_gap(self.proofs, self.procs)
        lowering_proof._name_gap(self.proofs, self.procs)
        for entry, pin in (('LiftAgreement', 'LIFT_PIN'), ('LiftResident', 'LIFT_SITES_PIN'),
                           ('LiftWidth', 'FILL_GAP_PIN'), ('TagWidth', 'NAME_GAP_PIN'),
                           ('LiftLinked', 'WHITE_SITES_PIN'), ('LiftBegin', 'WHITE_START_PIN'),
                           ('LiftFrom', 'LIFT_PIN')):
            with self.subTest(entry=entry):
                self.check_projection(entry, pin)

    def test_white_canvas_origin(self):
        self.check_changed_term('LiftPrefix', 'ufHeadEnd', 'ubFill) uiBefore',
                                'ubFill) (succ uiBefore)', entry='LiftLinked')

    def test_white_canvas_ordinal(self):
        self.check_changed_term('LiftCaller', 'ufCut', 'PtWindow base code ca fi :=',
                                'PtWindow base code (succ ca) fi :=', entry='LiftLinked')

    def test_white_call_word(self):
        self.check_changed_term('LiftReady', 'ueReady', 'vrMem r m (ip next);\n  let at :=',
                                'vrMem r m (ip (succ next));\n  let at :=', entry='LiftBegin')

    def test_white_ret_word(self):
        self.check_changed_term('LiftWhite', 'ueRet', 'let saved := srLoad u (swAdd (r eight) eight) eight',
                                'let saved := srLoad u (swAdd (r eight) seven) eight', entry='LiftBegin')

    def test_white_ret_site(self):
        self.check_changed_term('LiftWhite', 'ueFinish', 'vcT57 end (sites ib39 decide)',
                                'vcT57 end (sites ib38 decide)', entry='LiftBegin')

    def test_white_color_alias(self):
        self.check_changed_term('LiftFields', 'ueFields', 'let p := tuDoc r u ib90;',
                                'let p := srLoad u (swSub (tzBase r) ib50) eight;', entry='LiftBegin')

    def test_white_prefix_clock(self):
        self.check_changed_term('LiftFrom', 'ufClock', 'spRun step (add (succ n) ticks) start',
                                'spRun step (add n ticks) start', entry='LiftFrom')

    def test_lift_interval_bytes(self):
        # A lone changed RX byte inside either unvisited region cannot be
        # replaced by an equal-width placeholder or its assembly operand.
        lowering_proof._stage(self.proofs, self.source, self.pin)
        lowering_proof._canvas_images(self.proofs, self.procs)
        for name, quote, entry in (('brBlend', lowering_proof._fill_gap, 'LiftWidth'),
                                   ('brSame', lowering_proof._name_gap, 'TagWidth')):
            with self.subTest(entry=entry):
                group = self.procs.copy()
                i = next(i for i, p in enumerate(group) if p.name == name)
                p = group[i]
                group[i] = replace(p, data=bytes([p.data[0] ^ 1]) + p.data[1:])
                claims = quote(self.proofs, group)
                with self.assertRaisesRegex(ValueError, 'declaration ugLead0 failed type checking'):
                    lowering_proof._linked(self.proofs, entry, claims)
                with self.assertRaisesRegex(ValueError, 'gap inventory'):
                    quote(self.proofs, group[:i] + group[i+1:])

    def test_lift_call_operand(self):
        profile = self.stage_pair(self.source, self.pin)
        wrong = self.changed_operand('brPaint', 32, 0xffff8ee8, 0xffff8ee9)
        machine.verify(lowering_proof._paint_image(self.proofs, wrong))
        with self.assertRaisesRegex(ValueError, 'declaration ptView failed type checking'):
            lowering_proof._lift(self.proofs, self.source, profile)

    def test_lift_gap_width(self):
        self.check_changed_term('IntervalSizes', 'ubDistance', 'encU32 ibde ib6e', 'encU32 ibdd ib6e',
                                entry='LiftResident')

    def test_lift_loaded_endpoint(self):
        self.check_changed_term('LiftResident', 'ucResident',
                                '(pixel : GbAt b bpText m) (caller : GbAt (ubPaint b) ptText m) :\n    UcSites',
                                '(pixel : GbAt (succ b) bpText m) (caller : GbAt (ubPaint b) ptText m) :\n    UcSites',
                                entry='LiftResident')

    def test_lift_push_alias(self):
        # Change both the precondition and its eliminator, so only the
        # pixel-pointer readback can expose the conflicting stack write.
        self.check_changed_term('LiftPush', 'ucInputs', 'UcApart r ib90',
                                'Eq Nat (swAdd (r four) ib90) (ucRegs r seven)',
                                entry='LiftAgreement', occurrences=2)

    def test_lift_call_clock(self):
        self.check_changed_term('LiftTrace', 'ucJump', 'spRun step (succ n)', 'spRun step n', entry='LiftAgreement')

    def test_lift_stale_source(self):
        self.check_changed_term('LiftOriginal', 'udOriginal',
                                '(cyPainted d x y w h c m n k live span view count limit)', 'src',
                                entry='LiftAgreement')

    def test_clip_loaded_operands(self):
        profile = lowering_proof._stage(self.proofs, self.source, self.pin)
        # Each changed operand is reflected in both the assembly and RX.
        # The two exits have different rel32 encodings but a common target.
        for j, old, new in ((11, 0xc8, 0xc0), (21, 8, 4), (27, 0x143, 0x14a),
                            (29, 0x78, 0x50), (47, 8, 4), (57, 8, 4), (63, 0xbd, 0xc4)):
            with self.subTest(site=j):
                wrong = self.changed_operand('brFill', j, old, new)
                machine.verify(lowering_proof._pointer_image(self.proofs, wrong))
                with self.assertRaisesRegex(ValueError, 'declaration ckLayout failed type checking'):
                    lowering_proof._entry_fill(self.proofs, self.source, profile)

    def test_clip_saturating_subtraction(self):
        self.check_changed_term('ClipSubtract', 'cuValue', '(upd q zero zero) q', '(upd q zero one) q')

    def test_clip_guard_equality(self):
        self.check_changed_term('ClipGuard', 'cgJae', 'pick Nat ge zero one', 'pick Nat ge one zero')

    def test_clip_restored_base(self):
        self.check_changed_term('ClipDone', 'cjResume',
                                'Eq Nat (a eight) (r eight) -> Eq Nat (a seven)',
                                'Eq Nat (a eight) (r seven) -> Eq Nat (a seven)')

    def test_clip_observes_returned_ram(self):
        self.check_changed_term('ClipOutput', 'cjPaint',
                                'FvPixels pixels width x row w h c out ->',
                                'FvPixels pixels width x row w h c m ->')

    def test_clip_source_bypass(self):
        # A reapproved early return of the same value does not satisfy the
        # reflected jump-to-done witness, even without any paint effects.
        source = self.work / 'bypass'
        shutil.copytree(self.source, source)
        raster = source / 'Raster.form'
        text = raster.read_bytes()
        body, = re.findall(rb'(?ms)^proc brFill .*?^end\n', text)
        self.assertEqual(body.count(b'if y >= bottom goto done'), 1)
        changed = body.replace(b'if y >= bottom goto done', b'if y >= bottom goto wrong')
        raster.write_bytes(text.replace(body, changed[:-4] + b'wrong:\nreturn 0\nend\n'))
        profile = (source / 'Profile.form').read_bytes()
        row, = re.findall(rb'(?m)^cut brFill paint .* j5$', profile)
        pin = self.repin(source, profile.replace(row, row[:-2] + b'(ret (n 0x0))'), b'Raster')
        approved = self.stage_pair(source, pin)
        with self.assertRaisesRegex(ValueError, 'declaration cyShort failed type checking'):
            lowering_proof._entry_fill(self.proofs, source, approved)

    def test_pair_disagrees_with_standalone(self):
        profile = self.stage_pair(self.source, self.pin)
        # This coherent alternative loop branch passes its own machine gate.
        wrong = self.changed_operand('brFill', 109, 0x92, 0x96)
        machine.verify(lowering_proof._pointer_image(self.proofs, wrong))
        with self.assertRaisesRegex(ValueError, 'declaration pmFields failed type checking'):
            lowering_proof._called_fill(self.proofs, self.source, profile)

    def test_pair_relocated_target(self):
        # Resolve the row backedge against the inner-loop cut instead.
        self.check_changed_term('PairSuffix', 'pmLinked',
                                'pmLookup b fnStart ib51', 'pmLookup b flStart ib57')

    def test_pair_first_overlapping_byte(self):
        # The byte at fp - 113 aliases the top byte of the CALL push.
        self.check_changed_term('PairStack', 'pmHome', 'Le off ib60', 'Le off ib71')

    def test_pair_reject_steps(self):
        self.check_changed_term('PairNull', 'pmOutside', 'Le width x -> P ib1c', 'Le width x -> P ib1d')

    def test_pair_paint_steps(self):
        self.check_changed_term('PairResult', 'pmDuration', '(ftSteps w) h) ib4b', '(ftSteps w) h) ib4a')

    def test_pair_return_ram(self):
        self.check_changed_term('PairResult', 'pmDeliver',
                                'w h (pmInk r m) out ->', 'w h (pmInk r m) m ->')

    def check_pointer(self, source, pin, procs):
        profile = lowering_proof._stage(self.proofs, source, pin)
        _, pair = lowering_proof._pointer_image(self.proofs, procs)
        lowering_proof._pointer(self.proofs, source, profile, pair)

    def test_pointer_loaded_operands(self):
        # One coherent mutant per branch, plus the real CALL, y home,
        # pixel stride, base field and outside result.
        for proc, j, old, new, goal in (
                ('brFill', 67, 0xfffffe24, 0xfffffe25, 'pcCut'),
                ('brFill', 66, 0xe8, 0xf0, 'paPlaced'),
                ('brPixel', 12, 0xa1, 0xa8, 'bgLayout'),
                ('brPixel', 19, 0x84, 0x8b, 'bgLayout'),
                ('brPixel', 32, 0x56, 0x5d, 'bgLayout'),
                ('brPixel', 42, 4, 8, 'bgLayout'),
                ('brPixel', 46, 0x90, 0x98, 'bgLayout'),
                ('brPixel', 55, 0, 1, 'bgLayout')):
            with self.subTest(proc=proc, site=j):
                wrong = self.changed_operand(proc, j, old, new)
                machine.verify(lowering_proof._pointer_image(self.proofs, wrong))
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    self.check_pointer(self.source, self.pin, wrong)

    def test_pointer_matching_wrong_stride(self):
        source = self.work / 'pointer-stride'
        shutil.copytree(self.source, source)
        raster = source / 'Raster.form'
        text = raster.read_bytes()
        body, = re.findall(rb'(?ms)^proc brPixel .*?^end\n', text)
        self.assertEqual(body.count(b'x = x * 4'), 1)
        raster.write_bytes(text.replace(body, body.replace(b'x = x * 4', b'x = x * 8')))
        profile = (source / 'Profile.form').read_bytes()
        row, = re.findall(rb'(?m)^flow brPixel : .*$', profile)
        self.assertEqual(row.count(b'(n 0x4)'), 1)
        pin = self.repin(source, profile.replace(row, row.replace(b'(n 0x4)', b'(n 0x8)')), b'Raster')
        with self.assertRaisesRegex(ValueError, 'declaration puBody failed type checking'):
            self.check_pointer(source, pin, self.procs)

    def test_pointer_return_ip(self):
        self.check_changed_term('PointerCall', 'pcEnter',
                                '(pcMem r u (ip ib7e)) world) :=', '(pcMem r u (ip ib7d)) world) :=')

    def test_pointer_home(self):
        self.check_changed_term('PointerFrame', 'pdX', 'ib10 (r three) :=', 'ib08 (r three) :=')

    def test_pointer_return_ram(self):
        self.check_changed_term('PointerLoaded', 'pnRam',
                                'PdLive r m link (gdRam c) :=', 'PdLive r m link m :=')

    def test_pointer_inventory(self):
        with self.assertRaisesRegex(ValueError, 'missing or repeated brPixel'):
            self.check_pointer(self.source, self.pin, [p for p in self.procs if p.name != 'brPixel'])
        wrong = self.procs.copy()
        i = next(i for i, p in enumerate(wrong) if p.name == 'brPixel')
        wrong[i], wrong[i + 1] = wrong[i + 1], wrong[i]
        with self.assertRaisesRegex(ValueError, 'changed brPixel . brFill placement'):
            self.check_pointer(self.source, self.pin, wrong)

    def check_overlay(self, source, pin, procs):
        profile = lowering_proof._stage(self.proofs, source, pin)
        lowering_proof._overlay(self.proofs, source, profile, procs)

    def stage_tail(self, source, pin, procs):
        profile = lowering_proof._stage(self.proofs, source, pin)
        publish, = (p for p in procs if p.name == 'rfPublish')
        lowering_proof._layout(self.proofs, publish)
        lowering_proof._pair(self.proofs, procs)
        return profile, lowering_proof._overlay_image(self.proofs, procs)

    def test_overlay_tail_image(self):
        # The 70-site pair is correct. In the triple alone jump past PUSH.
        profile, _ = self.stage_tail(self.source, self.pin, self.procs)
        wrong = self.changed_operand('rfRaster', 28, 0x13, 0x14)
        machine.verify(lowering_proof._overlay_image(self.proofs, wrong))
        with self.assertRaisesRegex(ValueError, 'declaration otRasterFields failed type checking'):
            lowering_proof._idle_tail(self.proofs, self.source, profile)

    def test_overlay_tail_ram(self):
        self.check_changed_term('OverlayPublish', 'otDeliver',
                                'post (gdRam end) (RtOutside r m)', 'post m (RtOutside r m)')

    def test_overlay_loaded_operands(self):
        # Jump past PUSH, skip the find guard, use the wrong pointer
        # home, or alter the result. Change the witness and RX together.
        for proc, j, old, new, goal in (
                ('rfRaster', 25, 0xffffff0a, 0xffffff0b, 'ocRaw'),
                ('rfOverlay', 14, 0x11, 0x15, 'ovEntryLocal'),
                ('rfOverlay', 19, 0xe0, 0xe8, 'ovPointerEncoding'),
                ('rfOverlay', 25, 0x1d, 0x24, 'ovFindLocal'),
                ('rfOverlay', 33, 0, 1, 'ovResultEncoding')):
            with self.subTest(proc=proc, site=j):
                wrong = self.changed_operand(proc, j, old, new)
                machine.verify(lowering_proof._overlay_image(self.proofs, wrong))
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    self.check_overlay(self.source, self.pin, wrong)

    def test_overlay_source_guard(self):
        source = self.work / 'overlay-guard'
        shutil.copytree(self.source, source)
        display = source / 'Display.form'
        text = display.read_bytes()
        guard = b'if b == 0 goto find\n'
        self.assertEqual(text.count(guard), 1)
        display.write_bytes(text.replace(guard, b'if b == 1 goto find\n'))
        profile = (source / 'Profile.form').read_bytes()
        row = b'eq x3 (n 0x0) (j1 x1 x4) (c1 x1 x2 x3'
        self.assertEqual(profile.count(row), 1)
        pin = self.repin(source, profile.replace(row, row.replace(b'0x0', b'0x1')))
        with self.assertRaisesRegex(ValueError, 'declaration osIdle failed type checking'):
            self.check_overlay(source, pin, self.procs)

    def test_overlay_continuation(self):
        self.check_changed_term('OverlayCall', 'ocEnter',
                                '(ocMem r u (ip ib3e)) world) :=', '(ocMem r u (ip ib3d)) world) :=')

    def test_overlay_observes_returned_ram(self):
        self.check_changed_term('OverlayRun', 'ojRam',
                                'Eq SpMap (gdRam end) (odOut r m link)', 'Eq SpMap m (odOut r m link)')

    def test_overlay_inventory(self):
        with self.assertRaisesRegex(ValueError, 'missing or repeated rfOverlay'):
            self.check_overlay(self.source, self.pin, [p for p in self.procs if p.name != 'rfOverlay'])
        source = self.work / 'overlay-inventory'
        shutil.copytree(self.source, source)
        profile = (source / 'Profile.form').read_bytes()
        cut, = re.findall(rb'(?m)^cut slRange scalar .*\n', profile)
        pin = self.repin(source, profile.replace(cut, b''), b'Selection')
        with self.assertRaisesRegex(ValueError, 'reordered slRange source obligations'):
            self.check_overlay(source, pin, self.procs)
        (source / 'Profile.form').write_bytes(profile)
        selection = source / 'Selection.form'
        selection.write_bytes(selection.read_bytes() + b'\n')
        with self.assertRaisesRegex(ValueError, 'changed Selection'):
            self.check_overlay(source, self.pin, self.procs)

    def test_fill_loaded_operands(self):
        # Near JE, count load, ink load, both rel8 backedges, pitch load
        # and return value. First prove the new assembly matches its RX.
        for j, old, new, goal in (
                (72, 0x94, 0x9b, 'fkPack'), (84, 0xe0, 0xc8, 'fiPack'),
                (88, 0xd0, 0xe0, 'flPack'), (97, 0xd7, 0xdb, 'flPack'),
                (103, 0xc8, 0xc0, 'fnPack'), (109, 0x92, 0x96, 'fnPack'),
                (110, 0, 1, 'fePack')):
            with self.subTest(site=j):
                wrong = self.changed_operand('brFill', j, old, new)
                machine.verify(lowering_proof._fill_image(self.proofs, wrong))
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    self.check_rectangle(self.source, self.pin, wrong)

    def test_fill_frame_width(self):
        self.check_changed_term('FillObserve', 'fyOutside',
                                'SrOutside a (fyRow p pitch j) (mul four w)',
                                'SrOutside a (fyRow p pitch j) (mul three w)')

    def test_fill_observes_returned_ram(self):
        self.check_changed_term('FillResume', 'fvResult',
                                'pixelsAt : FvPixels pixels width x row w h c (gdRam end)',
                                'pixelsAt : FvPixels pixels width x row w h c m')

    def test_fill_matching_wrong_cuts(self):
        # Reapprove both source and mathematical flow. Their mutual
        # agreement cannot replace the independent source execution law.
        for cut, before, after, old, new, goal in (
                (b'fill', b'row = row + width', b'row = row + w', b'plus x6 x4', b'plus x6 x2', 'fyPaint'),
                (b'paint', b'row = call brPixel d x y', b'row = call brPixel d y x',
                 b'c1 x1 x2 x3', b'c1 x1 x3 x2', 'fwContinue'),
                (b'done', b'done:\nreturn 0', b'done:\nreturn 1', b'ret (n 0x0)', b'ret (n 0x1)', 'fwDone')):
            with self.subTest(cut=cut):
                source = self.work / goal
                shutil.copytree(self.source, source)
                raster = source / 'Raster.form'
                text = raster.read_bytes()
                body, = re.findall(rb'(?ms)^proc brFill .*?^end\n', text)
                self.assertEqual(body.count(before), 1)
                raster.write_bytes(text.replace(body, body.replace(before, after)))
                profile = (source / 'Profile.form').read_bytes()
                row, = re.findall(rb'(?m)^cut brFill ' + cut + rb' .*$', profile)
                self.assertEqual(row.count(old), 1)
                pin = self.repin(source, profile.replace(row, row.replace(old, new)), b'Raster')
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    self.check_rectangle(source, pin, self.procs)

    def test_fill_inventory(self):
        with self.assertRaisesRegex(ValueError, 'missing or repeated brFill'):
            self.check_rectangle(self.source, self.pin, [p for p in self.procs if p.name != 'brFill'])
        source = self.work / 'fill-inventory'
        shutil.copytree(self.source, source)
        profile = (source / 'Profile.form').read_bytes()
        cut, = re.findall(rb'(?m)^cut brFill line .*\n', profile)
        for replacement in (b'', cut + cut):
            pin = self.repin(source, profile.replace(cut, replacement), b'Raster')
            with self.assertRaisesRegex(ValueError, 'reordered brFill source obligations'):
                self.check_rectangle(source, pin, self.procs)
        (source / 'Profile.form').write_bytes(profile)
        raster = source / 'Raster.form'
        raster.write_bytes(raster.read_bytes() + b'\n')
        with self.assertRaisesRegex(ValueError, 'changed Raster'):
            self.check_rectangle(source, self.pin, self.procs)

    def test_raster_failed_continuation(self):
        self.check_changed_term('RasterFailure', 'rzBack',
                                '(blAtSite tail next (upd r seven', '(blAtSite tail (succ next) (upd r seven')

    def test_raster_saved_frame(self):
        # Four bytes of separation cannot protect a saved word against
        # the eight-byte write of Frame.output.
        self.check_changed_term('RasterSaved', 'rsSafeLoad',
                                'BlApart a (blXaf q m) ->', 'BlNarrow a (blXaf q m) ->')

    def test_raster_outer_continuation(self):
        self.check_changed_term('RasterEpilogue', 'reBack',
                                '(blAtSite tail next (upd r seven', '(blAtSite tail (succ next) (upd r seven')

    def test_raster_delivers_final_ram(self):
        self.check_changed_term('RasterTail', 'rtDeliver',
                                'post (gdRam end) (RtOutside r m)',
                                'post m (RtOutside r m)')

    def test_call_target(self):
        # A displacement larger by one jumps past PUSH. Both a stale RX
        # byte and a coherent change to the assembly operand must fail.
        index = next(i for i, proc in enumerate(self.procs) if proc.name == 'rfRaster')
        caller = self.procs[index]
        offset = sum(s.size for s in caller.code[:28])
        self.assertEqual(caller.data[offset:offset+5], bytes.fromhex('e813000000'))
        data = bytearray(caller.data)
        data[offset+1] += 1
        for coherent, goal in [(False, 'clCallEncoding'), (True, 'clLandingOffset')]:
            with self.subTest(coherent=coherent):
                code = caller.code.copy()
                if coherent:
                    code[28] = replace(code[28], digits=bytes(data[offset+1:offset+5]))
                wrong = self.procs.copy()
                wrong[index] = replace(caller, code=code, data=bytes(data))
                if coherent:
                    machine.verify(lowering_proof._pair(self.proofs, wrong))
                with self.assertRaisesRegex(ValueError, f'declaration {goal} failed type checking'):
                    lowering_proof.check(self.proofs, self.source, self.pin, wrong)

    def test_missing_caller(self):
        with self.assertRaisesRegex(ValueError, 'missing or repeated rfRaster'):
            lowering_proof.check(self.proofs, self.source, self.pin,
                                 [p for p in self.procs if p.name != 'rfRaster'])

    def repin(self, source, text, module=b'Display'):
        prefix = b'module ' + module + b' '
        text = re.sub(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$',
                      prefix + build.proof_sources.closure(source, module.decode('ascii')), text)
        (source / 'Profile.form').write_bytes(text)
        return '2:' + sha256(text).hexdigest() + ':' + self.pin.split(':', 2)[2]

    def test_wrong_shared_output_slot(self):
        # Keep both independent executions intact. Only the mathematical
        # publication destination changes, with its source digest refreshed.
        source = self.work / 'wrong-slot'
        shutil.copytree(self.source, source)
        spec = source / 'PublishSpec.form'
        text = spec.read_bytes()
        self.assertEqual(text.count(b'0x1c'), 1)
        spec.write_bytes(text.replace(b'0x1c', b'0x18'))
        pin = self.repin(source, (source / 'Profile.form').read_bytes())
        with self.assertRaisesRegex(ValueError, 'declaration blEffect failed type checking'):
            lowering_proof.check(self.proofs, source, pin, self.procs)

    def test_matching_source_and_flow_but_wrong_return(self):
        # Even an independently re-approved source and flow must give the
        # result of the same machine steps, not just agree with each other.
        source = self.work / 'wrong-result'
        shutil.copytree(self.source, source)
        display = source / 'Display.form'
        end = b'store32 r bytes Notice_bytes\nreturn 1'
        self.assertEqual(display.read_bytes().count(end), 1)
        display.write_bytes(display.read_bytes().replace(end, end[:-1] + b'2'))
        profile = source / 'Profile.form'
        text = profile.read_bytes()
        flow, = re.findall(rb'(?m)^flow rfPublish : .*$', text)
        self.assertEqual(flow.count(b'ret (n 0x1)'), 1)
        text = text.replace(flow, flow.replace(b'ret (n 0x1)', b'ret (n 0x2)'))
        pin = self.repin(source, text)
        with self.assertRaisesRegex(ValueError, 'declaration blDone failed type checking'):
            lowering_proof.check(self.proofs, source, pin, self.procs)

    def test_missing_endpoint_aborts_publication(self):
        def private_link(root, exe):
            shutil.copyfile(self.work / build.BINARY.name, exe)
            shutil.copytree(self.work / 'assembly', root / 'assembly')
            shutil.copytree(self.source, root / 'form')
            (root / 'form/Lowering.form').write_bytes(b'')

        out = self.work / 'out'
        out.mkdir()
        previous = out / build.BINARY.name
        previous.write_bytes(b'previous')
        # A positive result for every batch cannot replace the separate
        # source-to-machine claim. The future must be awaited before commit.
        with patch.object(build, 'link', private_link), patch.object(machine, 'verify'), \
                self.assertRaisesRegex(ValueError, 'lowering proof closure'):
            build.build(out)
        self.assertEqual(previous.read_bytes(), b'previous')
        self.assertEqual(list(out.iterdir()), [previous])

    def test_wrong_field_with_matching_assembly_and_loaded_bytes(self):
        # A bad lowering can agree perfectly with the assembler and the ELF.
        # Load height twice instead of width followed by height. Update the
        # field in both inputs to Machine.form, not the original source flow.
        proc, = (p for p in self.procs if p.name == 'rfPublish')
        code, data = proc.code.copy(), bytearray(proc.data)
        j = next(i for i, site in enumerate(code) if site.op == 'q')
        pos = sum(site.size for site in code[:j + 1]) - 1
        self.assertEqual((code[j].digits, data[pos]), (b'\x48', 72))
        code[j] = replace(code[j], digits=b'\x50')
        data[pos] = 80
        altered = replace(proc, code=code, data=bytes(data))
        machine.verify(machine.quote(self.proofs, 'Control', [altered]))
        wrong = [altered if p is proc else p for p in self.procs]
        with self.assertRaisesRegex(ValueError, 'declaration blEdge7 failed type checking'):
            lowering_proof.check(self.proofs, self.source, self.pin, wrong)

    def test_changed_source_and_missing_proof(self):
        other = self.work / 'changed'
        shutil.copytree(self.source, other)
        display = other / 'Display.form'
        original = display.read_bytes()
        display.write_bytes(original + b'\n')
        with self.assertRaisesRegex(ValueError, 'changed Display'):
            lowering_proof.check(self.proofs, other, self.pin, self.procs)
        display.write_bytes(original)
        (other / 'Lowering.form').write_bytes(b'')
        with self.assertRaisesRegex(ValueError, 'lowering proof closure'):
            lowering_proof.check(self.proofs, other, self.pin, self.procs)


if __name__ == '__main__':
    unittest.main()
