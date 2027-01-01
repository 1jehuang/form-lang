"""Exercise proposed flow contracts against the real pinned Form checker."""

import hashlib
import os
import pathlib
import subprocess
import tempfile
import unittest

if __package__:
    from . import build
    from .flow import candidate
else:
    import build
    from flow import candidate


FORM = pathlib.Path(__file__).resolve().parents[1] / "form"


class FlowTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR"))
        self.addCleanup(temp.cleanup)
        self.work = pathlib.Path(temp.name).resolve()

    def source(self, stem, text):
        path = self.work / f"{stem}.form"
        path.write_text(text)
        return path

    def assemble(self, modules, profile, reject=None):
        self.source("Model", profile)
        inventory = " ".join(path.stem for path in modules)
        pin = f"2:{hashlib.sha256(profile.encode()).hexdigest()} {inventory}"
        with tempfile.TemporaryDirectory(dir=self.work) as out:
            # A mutation near the end of Display can require virtually
            # the entire production proof. A timeout is never a rejection.
            result = subprocess.run(
                [FORM, "--assembly-set", "--architecture", pin, modules[0], out],
                cwd=self.work, capture_output=True, text=True, timeout=120 if len(modules) > 2 else 45,
            )
            files = {p.name for p in pathlib.Path(out).iterdir()}
            if reject:
                self.assertEqual(result.returncode, 1, result)
                self.assertIn(reject, result.stderr)
                self.assertFalse(files)
            else:
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(files, {f"{path.stem}.s" for path in modules})

    def test_joint_recursion_liveness_and_stale_cut(self):
        types = self.source("Types", """layout Pair where
  tag : 8; value : 8
""")
        private = self.source("PrivateTypes", "layout Stats where count : 8; last : 8\n")
        root = self.source("Root", """system implements Model
proc bounce p n
local v
if n == 0 goto base
v = call scan p n
v = v % n
return v
base:
return n
end
""")
        peer = self.source("Peer", """import Types
import PrivateTypes
system implements Model
const Mask 0xA
const Folded Mask ^ 3
string Name "abc"
space Spare 512
proc scan p n
local b x tmp unused
tmp = addr Name
call bounce tmp n
b = addr Spare
loop:
if n <= 0 goto done
x = load64 p Pair_value
if x != 0 goto join
x = call bounce p Folded
join:
store64 b x Stats_last
n = n - 1
p = p + Pair_size
goto loop
done:
return b
end
""")
        modules = [root, peer]
        profile = candidate(modules)
        self.assertIn("proc bounce 2 ---d-/rwad- scan\n", profile)
        self.assertIn("proc scan 2 rwa--/rwad- bounce\nflow scan Name Spare :", profile)
        self.assertIn("cut scan loop p n b :", profile)
        self.assertIn("cut scan join p n b x :", profile)
        self.assertEqual(profile.count("\ncut "), 2)
        self.assemble(modules, profile)

        def closure():
            raw = b"Peer\0" + peer.read_bytes() + b"\0Types\0" + types.read_bytes() + b"\0"
            return hashlib.sha256(raw + b"PrivateTypes\0" + private.read_bytes() + b"\0").hexdigest()

        old = closure()
        peer.write_text(peer.read_text().replace("n = n - 1", "n = n - 2"))
        self.assemble(modules, profile, "architecture source closure differs")
        # Refresh both byte pins, not the approved expression at the join.
        self.assemble(modules, profile.replace(old, closure()), "ArchFlow_scan_join failed type checking")

    def test_operators_and_short_joins(self):
        caller = self.source("Caller", """system implements Model
const Slot 2 2
proc run p n
local a b
again:
a = call tick
b = a
if a > n goto stop
if b < 1 goto again
if n >= 12 goto stop
a = load8 p
store8 p a
a = load16 p Slot
store16 p a Slot
a = load32 p 4
store32 p a 4
a = a -% b
a = a * n
a = a / b
a = a & 255
a = a | 0x100
a = a ^ b
a = a << 1
a = a >> 2
a = a + a
a = a + a
return a
stop:
return b
end
proc tick
local x
x = call countdown 1
return x
end
proc countdown n
if n == 0 goto finish
n = n - 1
n = call countdown n
return n
finish:
return n
end
""")
        modules = [caller]
        profile = candidate(modules)
        self.assertIn("proc run 2 rw-d-/rw-d- tick\nflow run : j1 x1 x2\n", profile)
        self.assertIn("wrap ", profile)
        self.assertNotIn("cut run stop", profile)
        self.assertIn("flow tick : c1 (n 0x1) ret\n", profile)
        self.assertIn("proc countdown 1 -----/----- countdown\n", profile)
        self.assemble(modules, profile)

    def test_single_sealed_closure(self):
        pin = (build.HERE / 'profile.pin').read_text().strip()
        raw = (build.HERE / 'Profile.form').read_bytes()
        approved, inventory = pin.split(' ', 1)
        for name, altered, data in (
                ('duplicate', pin + ' Core', raw),
                ('downgrade', approved.rsplit(':', 1)[0] + ' ' + inventory, raw),
                ('mismatch', pin, raw + b'\n')):
            contracts = self.work / name
            contracts.mkdir()
            (contracts / 'profile.pin').write_text(altered)
            (contracts / 'Profile.form').write_bytes(data)
            with self.assertRaisesRegex(SystemExit, 'invalid architecture or pin'):
                build.component(self.work, contracts, contracts / 'out')
            self.assertFalse((contracts / 'out').exists())

    def test_stale_runtime_peer_aborts_entire_set(self):
        # A runtime change now blocks admission of Core, layout and CSS too.
        self.copy_sources()
        peer = self.work / 'History.form'
        peer.write_bytes(peer.read_bytes() + b'# stale\n')
        assembly = self.work / 'assembly'
        with self.assertRaisesRegex(SystemExit, 'architecture source closure differs'):
            build.component(self.work, build.HERE, assembly)
        self.assertFalse(list(assembly.iterdir()))

    def test_transitive_proof_snapshot(self):
        self.copy_sources()
        proofs = build.proof_sources
        approved, files = proofs.resolve(build.HERE, 'Display')
        self.assertEqual((approved, files), proofs.resolve(self.work, 'Display'))
        self.assertTrue(proofs.LIBRARY_NAMES <= files.keys())
        # A deeply imported library must come from this snapshot, not
        # another copy resolved relative to the checkout or process cwd.
        path = self.work / 'WordRing.form'
        path.write_bytes(path.read_bytes() + b'# changed\n')
        self.assertNotEqual(approved, proofs.resolve(self.work, 'Display')[0])
        with self.assertRaisesRegex(SystemExit, 'architecture source closure differs'):
            build.component(self.work, build.HERE, self.work / 'assembly')
        self.assertFalse(list((self.work / 'assembly').iterdir()))
        path.unlink()
        with self.assertRaises(FileNotFoundError):
            proofs.resolve(self.work, 'Display')

    def test_renderer_receipts(self):
        report = ''.join(f'checked {name} by term\n' for name in build.RENDERER_CLAIMS)
        build.renderer_receipts(report)
        for claim in ('ramTransfer', 'retainedPublication', 'stableRam', 'ArchLaw_stableRam'):
            line = f'checked {claim} by term\n'
            for bad in (report.replace(line, ''), report + line):
                with self.subTest(claim=claim), self.assertRaisesRegex(SystemExit, claim):
                    build.renderer_receipts(bad)
        with self.assertRaisesRegex(SystemExit, 'axiom'):
            build.renderer_receipts(report + 'axioms: invented\n')

    def pixel_modules(self):
        here = pathlib.Path(__file__).resolve().parent
        for name in ('Types', 'RenderModel', 'SurfaceModel', 'NameModel', 'PixelMemory', 'FillModel'):
            self.source(name, (here / (name + '.form')).read_text())
        return [self.source(name, (here / (name + '.form')).read_text().replace(
                'system implements Profile', 'system implements Model')) for name in ('Core', 'Raster')]

    def test_independent_pixel_contract(self):
        modules = self.pixel_modules()
        self.assemble(modules, candidate(modules))
        raster = modules[-1]
        body = raster.read_text()
        self.assertIn('x = x * 4\np = load64 d Doc_pixels', body)
        raster.write_text(body.replace('x = x * 4\np = load64 d Doc_pixels',
                                       'x = x * 8\np = load64 d Doc_pixels'))
        # Unlike stale-cut rejection this checks the independent theorem,
        # not the proposal tool: even a new flow now fails admission.
        self.assemble(modules, candidate(modules), 'fPixelInside failed type checking')

    def test_composition_proposals(self):
        source = self.source('Demo', 'system implements Model\nproc id x\nreturn x\nend\n')
        text = source.read_text()
        claim = '# compose id IdGoal idTotal\n'
        self.assertNotIn('compose ', candidate([source]))
        source.write_text(text + claim)
        self.assertTrue(candidate([source]).endswith(claim[2:]))
        for bad in [claim + claim, '# compose id IdGoal\n', '# compose missing IdGoal idTotal\n']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'composition'):
                source.write_text(text + bad)
                candidate([source])

    def test_linked_paint(self):
        self.repropose(self.render_modules(), [
            ('Core', 'foldTotal', 'if c < 65 goto other', 'if c < 66 goto other'),
            ('Core', 'compareTotal', 'y = load8 b\nif x == y', 'y = load8 a\nif x == y'),
            ('Core', 'nameTotal', 'ok = call brCompare a b 0', 'ok = call brCompare a a 0'),
            ('Actions', 'linkTotal', 'node = load64 node Node_link\nnone:',
             'node = load64 node Node_name\nnone:'),
            ('Paint', 'canvasTotal', 'if ok != 0 goto test', 'if ok == 0 goto test'),
            ('Paint', 'canvasTotal', 'node = node + Node_size', 'node = node + 8'),
            ('Paint', 'canvasTotal', 'if fill <= 0xffffff goto found', 'if fill < 0xffffff goto found'),
            ('Paint', 'boxTotal', 'call brFill d x y w h fill', 'call brFill d x y w h border'),
            ('Paint', 'choiceTotal', 't = type & 1', 't = type & 2'),
            ('Paint', 'solidTotal', 'outline:\nif link == 0 goto done', 'outline:\nif link != 0 goto done'),
            ('Paint', 'solidExec', '@brBox @bpChoice', '- @bpChoice'),
            ('Paint', 'paintTotal', 'call brFill d 0 top width height color',
             'call brFill d 0 top height width color'),
            ('Paint', 'paintTotal', 'r = r + Draw_size', 'r = r + 8'),
            ('Paint', 'paintTotal', 'n = n - 1\ngoto loop\ndone:', 'n = n - 0\ngoto loop\ndone:'),
            ('Paint', 'paintTotal', 'if error != 0 goto fail', 'if error == 0 goto fail'),
        ])

    def test_fill_progress_and_memory(self):
        modules = self.pixel_modules()
        raster = modules[-1]
        source = raster.read_text()
        for old, new, goal in [
                ('store32 p rgb\np = p + 4', 'rgb = rgb + 1\nstore32 p rgb\np = p + 4', 'fRows'),
                # Projections in place of the real pure operators would
                # silently turn these color changes into identity functions.
                ('store32 p rgb\np = p + 4', 'rgb = rgb ^ 1\nstore32 p rgb\np = p + 4', 'fRows'),
                ('store32 p rgb\np = p + 4', 'rgb = rgb -% 1\nstore32 p rgb\np = p + 4', 'fRows'),
                ('store32 p rgb\np = p + 4', 'store32 p rgb\nstore32 p rgb\np = p + 4', 'fRows'),
                ('store32 p rgb\np = p + 4', 'store16 p rgb\np = p + 4', 'fRows'),
                ('p = p + 4\nif p < stop', 'p = p + 0\nif p < stop', 'fRows'),
                ('row = row + width', 'row = row + width\nrow = row + 4', 'fRows'),
                ('if limit >= w goto clipY', 'if limit < w goto clipY', 'fEntry'),
                ('if y < bottom goto line\ndone:\nreturn 0', 'if y < bottom goto line\ndone:\nreturn 1', 'fillTotal')]:
            with self.subTest(new=new):
                self.assertEqual(source.count(old), 1)
                raster.write_text(source.replace(old, new))
                # Recompute the implementation and flow together. The total
                # proof is checked before the older single-segment equations.
                self.assemble(modules, candidate(modules), goal + ' failed type checking')

    def test_point_readback(self):
        # Recheck the postconditions independently of the approved source
        # hash. The witness must work with the actual brFill and brPixel.
        modules = self.pixel_modules()
        raster = modules[-1]
        raster.write_text(raster.read_text().replace('import FillModel\n',
                                                     'import FillModel\nimport PointModel\n'))
        self.source('PointModel', (build.HERE / 'PointModel.form').read_text())
        self.repropose(modules, [
            ('PointModel', 'pointClipped', 'i j x y w h) (FEq V (see out) rgb)',
             'i j x y h w) (FEq V (see out) rgb)'),
            ('PointModel', 'pointClipped', '(FEq V (see out) (see mem))) :=',
             '(FEq V (see out) rgb)) :='),
            ('PointModel', 'pointScreen',
             'doc rgb mem out) :\n    FEq V (read (fillAddress V n plus sat mul load doc i j) out)',
             'doc rgb mem out) :\n    FEq V (read (fillAddress V n plus sat mul load doc j i) out)'),
        ], owner=raster)

    def test_layer_readback(self):
        modules = self.render_modules()
        self.repropose(modules, [
            ('LayerModel', 'layerColors', '(ink p) u -> P p i c u) -> P first count paper final',
             'c u -> P p i c u) -> P first count paper final'),
            ('LayerModel', 'solidRGB', 'load (load p (n rDrawNode)) (n rNodeFill)',
             'load (load p (n rDrawNode)) (n rBorder)'),
            ('GeometricModel', 'geometricPixel', 'keep p k c u more outside', 'keep p k (ink p) u more outside'),
            ('UniqueModel', 'pixelMatch', 'paper expected -> FEq V final expected',
             'paper expected -> FEq V final paper'),
            ('ColorModel', 'publishedColors', 'FEq V ret (n rOne) ->', 'FEq V ret (n rZero) ->'),
        ], owner=self.work / 'Display.form')

    def test_concrete_surface(self):
        # Reapprove all source digests. Even agreement with a newly
        # proposed flow cannot establish one of these false byte laws.
        self.repropose(self.render_modules(), [
            ('BoundedOps', 'cwTimesN', 'cwOf (mul (cwN x) (cwN y))', 'cwOf (add (cwN x) (cwN y))'),
            ('PackedModel', 'pkReduced', 'mul four (pkCell w x row)', 'mul eight (pkCell w x row)'),
            ('PixelObserve', 'pxObserved', 'use r g b (bytes', 'use b g r (bytes'),
            ('Retained', 'retainedRead', 'slot one rNoticeSize -> slot one rStatus',
             'slot one rNoticeSize -> slot one rNoticeSize'),
            ('RamTransfer', 'ramCopy', 'agree three decide', 'agree two decide'),
        ], owner=self.work / 'Display.form')

    def test_linked_publication(self):
        self.repropose(self.render_modules(), [
            ('Display', 'overlayTotal', 'if b == 0 goto find', 'if b != 0 goto find'),
            ('Display', 'overlayTotal', 'start = load64 match Match_start', 'start = load64 match Match_stop'),
            ('Display', 'rasterTotal', 'if t == 0 goto fail\na = load64 f Frame_anchor',
             'if t != 0 goto fail\na = load64 f Frame_anchor'),
            ('Display', 'rasterTotal', 't = call rfPublish f d', 't = call rfPublish d f'),
            ('Display', 'rasterTotal', 't = call rfPublish f d\nreturn t', 't = call rfPublish f d\nreturn 0'),
            ('Display', 'publishTotal', 'store64 f pixels Frame_output', 'store64 f pixels Frame_reply'),
            ('Display', 'publishTotal', 'store32 r bytes Notice_bytes', 'store32 r bytes Notice_bottom'),
        ])

    def test_linked_presentation(self):
        self.repropose(self.render_modules(), [
            ('Actions', 'editableTotal', 'if node == 0 goto no\ndisp = load64 node Node_display',
             'if node != 0 goto no\ndisp = load64 node Node_display'),
            ('Display', 'labelTotal', 'store8 dst 0\nempty:', 'store8 dst 1\nempty:'),
            ('Display', 'noticeTotal', 'store32 r t Notice_draws', 'store32 r t Notice_nodes'),
            ('Display', 'noticeTotal', 'call brLabel p 256 t\np = r + Status_data',
             'call brLabel p 256 t\np = r + Notice_size'),
            ('Display', 'presentTotal', 't = call rfRaster f d', 't = call rfRaster d f'),
            ('Display', 'stableDispatch', 'if t != 0 goto bad\nt = call rfPresent f d',
             'if t == 0 goto bad\nt = call rfPresent f d'),
            ('Display', 'stableDispatch', 'if op != 12 goto done', 'if op != 13 goto done'),
        ])

    def test_independent_query_hex_contract(self):
        source = pathlib.Path(__file__).with_name('Percent.form').read_text()
        percent = self.source('Percent', source.replace('system implements Profile',
                                                        'system implements Model'))
        modules = [percent]
        self.assemble(modules, candidate(modules))
        # Re-propose the entire flow after excluding F from the uppercase range.
        body = percent.read_text()
        self.assertIn('if d < 6 goto letter', body)
        percent.write_text(body.replace('if d < 6 goto letter', 'if d < 5 goto letter'))
        self.assemble(modules, candidate(modules), 'queryHexDigit failed type checking')

    def test_reviewed_profiles(self):
        pin, *names = (build.HERE / 'profile.pin').read_text().split()
        version, digest, key = pin.split(':')
        self.assertEqual(version, '2')
        self.assertRegex(key, r'^[0-9a-f]{64}$')
        self.assertEqual(names.count('Core'), 1)
        plan = candidate([build.HERE / (name + '.form') for name in names])
        plan += f'contract {key}\n'
        self.assertEqual((build.HERE / 'Profile.form').read_text(), plan)
        self.assertEqual(digest, hashlib.sha256(plan.encode()).hexdigest())

    def copy_sources(self):
        for path in build.proof_sources.inputs().values():
            if path.stem != 'Profile':
                self.source(path.stem, path.read_text())

    def test_render_key_rejects_missing_law_after_repin(self):
        # A refreshed source digest cannot authorize a smaller mathematical job.
        self.copy_sources()
        for theorem in ('blockPlacement', 'cascadeWinner', 'frameCommit', 'stableColors', 'stableRam'):
            with self.subTest(theorem=theorem):
                self.check_reduced_profile(theorem)

    def check_reduced_profile(self, theorem):
        pin, *names = (build.HERE / 'profile.pin').read_text().split()
        profile = (build.HERE / 'Profile.form').read_text()
        law, = (line for line in profile.splitlines(True) if line.startswith(f'law {theorem} '))
        reduced = profile.replace(law, '')
        contracts = self.work / theorem
        contracts.mkdir()
        (contracts / 'Profile.form').write_text(reduced)
        digest = hashlib.sha256(reduced.encode()).hexdigest()
        key = pin.split(':')[2]
        (contracts / 'profile.pin').write_text(f"2:{digest}:{key} {' '.join(names)}\n")
        assembly = contracts / 'out'
        with self.assertRaisesRegex(SystemExit, 'architecture contract differs'):
            build.component(self.work, contracts, assembly)
        self.assertFalse(list(assembly.iterdir()))

    def render_modules(self):
        names = (build.HERE / 'profile.pin').read_text().split()[1:]
        for path in build.proof_sources.inputs().values():
            if path.stem != 'Profile':
                self.source(path.stem, path.read_text().replace('system implements Profile',
                                                               'system implements Model'))
        return [self.work / (name + '.form') for name in names]

    def test_grid_sum_rejects_matching_wrong_edge_bias(self):
        # The implementation and its local equation still agree. The
        # span theorem independently fixes the half-pixel threshold.
        modules = self.render_modules()
        path = self.work / 'Raster.form'
        body = path.read_text()
        for old, new in [('left = left + 50', 'left = left + 49'),
                         ('let left := plus (mul index pitch) (n 0x32)',
                          'let left := plus (mul index pitch) (n 0x31)')]:
            self.assertEqual(body.count(old), 1)
            body = body.replace(old, new)
        path.write_text(body)
        self.assemble(modules, candidate(modules), 'gridSum failed type checking')

    def test_gutter_balance_rejects_matching_wrong_model(self):
        # Make *both* the model and all four uses take one third of the
        # spare space. The local correspondence equations now agree, but
        # two copies of the result no longer account for the spare pixels.
        modules = self.render_modules()
        for stem, count in [('Layout', 1), ('Lines', 2), ('Flex', 1)]:
            path = self.work / (stem + '.form')
            source = path.read_text()
            self.assertEqual(source.count(' / 2\n'), count)
            path.write_text(source.replace(' / 2\n', ' / 3\n'))
        model = self.work / 'RenderModel.form'
        source = model.read_text()
        self.assertEqual(source.count('divide spare (n 0x2)'), 1)
        model.write_text(source.replace('divide spare (n 0x2)', 'divide spare (n 0x3)'))
        self.assemble(modules, candidate(modules), 'gutterBalance failed type checking')

    def test_independent_render_contracts(self):
        # Isolate semantic checking from both the contract key and source
        # digests. Supply *new* flows and pins for each broken implementation.
        # It has to be the named theorem that fails, before any assembly.
        modules = self.render_modules()
        mutations = [
            ('Document', 'openPolicy', 'if limited == 0 goto bad', 'if limited != 0 goto bad'),
            ('Document', 'viewportRange', 'if height > 3072', 'if height >= 3072'),
            ('Document', 'documentStart', 'call brParse d p len', 'call brParse d len p'),
            ('Document', 'localScriptsOnly', 'remaining = 32', 'remaining = 33'),
            ('Pipeline', 'styleRollback', 'store64 d mark Doc_used', 'store64 d used Doc_used'),
            ('Pipeline', 'styleRetry', 'if error != 3 goto fail', 'if error == 3 goto fail'),
            ('Pipeline', 'retainedIndex', 'if i > n goto none', 'if i >= n goto none'),
            ('Pipeline', 'stableGeometry', 'if pass >= 5 goto fail', 'if pass > 5 goto fail'),
            ('Pipeline', 'stableGeometry', 'if after != before goto supply', 'if after == before goto supply'),
            ('Interaction', 'actionableRun', 'call baIsLabel node', 'call baIsLabel r'),
            ('Interaction', 'activationBits', 'bit = flags >> 1', 'bit = flags >> 2'),
            ('Display', 'presentTotal', 'store32 r 7 Notice_kind', 'store32 r 0 Notice_kind'),
            ('Display', 'frameCommit', 'call brHighlight d a b', 'call brHighlight d b a'),
            ('Display', 'frameCommit', 'call brMatch d start stop', 'call brMatch d stop start'),
            ('Display', 'publishTotal', 'bytes = bytes * 4', 'bytes = bytes * 8'),
            ('Png', 'pngBigEndian', 'b = x >> 24', 'b = x >> 23'),
            ('PngOut', 'pngBitLimit', 'if n > limit goto fail', 'if n >= limit goto fail'),
            ('Inflate', 'deflateBitLimit', 'if next > limit goto bad', 'if next >= limit goto bad'),
            ('Inflate', 'deflateWindow', 'if distance > i goto bad', 'if distance >= i goto bad'),
            ('Inflate', 'adlerTrailer', 'b = b + a', 'b = b + x'),
            ('PngPass', 'bitmapCapacity', 'if n > capacity goto bad', 'if n >= capacity goto bad'),
            ('PngColor', 'transferRoot', 'if b >= a goto done', 'if b > a goto done'),
            ('PngIn', 'paethComposition', 'if pa > pb goto up', 'if pa >= pb goto up'),
            ('PngIn', 'paethComposition', 'y = b - a', 'y = a - b'),
            ('Url', 'submissionOrigin', 'call brOrigin base out', 'call brOrigin base base'),
            ('Query', 'fragmentExcluded', 'stop = call buPart start 35', 'stop = call buPart start 63'),
            ('Script', 'noScriptOwner', 'call jsRun doc source 0', 'call jsRun doc source 1'),
            ('Menus', 'menuWhitespace', 'if c == 12 goto scan', 'if c == 11 goto scan'),
            ('Media', 'mediaBoundary', 'if scaled < limit goto no', 'if scaled <= limit goto no'),
            ('Defaults', 'cascadeWinner', 'if priority < previous', 'if priority <= previous'),
            ('Style', 'siblingFilter', 'csValueMatch doc p tag 61 0', 'csValueMatch doc p tag 94 0'),
            ('Style', 'groupWinner', 'if score <= rank goto next', 'if score >= rank goto next'),
            ('Layer', 'layerOrder', 'offset = 0x5000000 - offset', 'offset = 0x5000000 + offset'),
            ('Defaults', 'innerBoxHeight', 'sides = sides * 2', 'sides = sides * 1'),
            ('Layout', 'sizingMode', 'if t == 0 goto size', 'if t != 0 goto size'),
            ('Layout', 'heightFloor', 't = load64 n Node_minH', 't = load64 n Node_reqH'),
            ('Layout', 'measuredCh', 'value = value / 100', 'value = value / 10'),
            ('Layout', 'minWidth', 'if w >= limit goto edges', 'if w <= limit goto edges'),
            ('Layout', 'insetFloor', 'if w >= t goto fit', 'if w <= t goto fit'),
            ('Layout', 'blockPlacement', 't = t / 2', 't = t / 3'),
            ('Layout', 'maxWidth', 'if w <= limit goto floor', 'if w >= limit goto floor'),
            ('Layout', 'blockDispatch', 'lyBlock doc n x y w count', 'lyBlock doc n y x w count'),
            ('Layout', 'recordGeometry', 'store64 p w Draw_w', 'store64 p h Draw_w'),
            ('Lines', 'wordFit', 'if t <= room goto ready', 'if t < room goto ready'),
            ('Vars', 'variableWinner', 'if score < previous', 'if score <= previous'),
            ('Css', 'clampOrder', 'if wanted <= hi goto floor', 'if wanted >= hi goto floor'),
            ('Flex', 'basisLimit', 'width = width + 50', 'width = width + 49'),
            ('Tables', 'containedSide', 'out = out / units', 'out = out / pixels'),
            ('Tables', 'containAspect', 'if a > b goto wide', 'if a < b goto wide'),
            ('Flex', 'shrinkFloor', 'if value < minimum goto no', 'if value <= minimum goto no'),
            ('Overflow', 'overflowWidth', 'room = right - x', 'room = right + x'),
            ('Overflow', 'cropStep', 'skip = skip + cut', 'skip = skip - cut'),
            ('Flex', 'rowGap', 'used = used + gap', 'used = used - gap'),
            ('Flex', 'rowFit', 'if used > room goto full', 'if used >= room goto full'),
            ('Flex', 'justifyContent', 't = spare / 2', 't = spare / 3'),
            ('Tables', 'freezeColumn', 'if w > share', 'if w >= share'),
            ('Raster', 'fRows', 'p = p + 4', 'p = p + 8'),
            ('Raster', 'coverageBlend', 'alpha = alpha + k', 'alpha = alpha - k'),
            ('Defaults', 'fixedPitch', 'cell = cell - tight', 'cell = cell + tight'),
            ('Defaults', 'gridMeasure', 'width = width + 5000', 'width = width + 500'),
            ('Raster', 'cellChoice', 'index = index - 1', 'index = index - 2'),
            ('Raster', 'cellEdges', 'right = right - left', 'right = right + left'),
            ('Raster', 'glyphAdvance', 'cursor = cursor + space', 'cursor = cursor + font'),
            ('Paint', 'paintTotal', 'if h <= top goto skip', 'if h < top goto skip'),
            ('Paint', 'bandSource', 'crop = w << 32', 'crop = w << 31'),
            ('Paint', 'bandRadius', 'bound:\nw = crop >> 32', 'bound:\nw = crop >> 31'),
            ('Paint', 'bandEdge', 'offset = offset - cut', 'offset = offset + cut'),
            ('Paint', 'bandBorders', 'b = w - side', 'b = w + side'),
            ('Paint', 'bandInterior', 'span 1 fill', 'span 2 fill'),
            ('Actions', 'hitBounds', 'if x >= w goto loop', 'if x > w goto loop'),
        ]
        self.repropose(modules, mutations)

    def repropose(self, modules, mutations, owner=None):
        for stem, law, original, broken in mutations:
            with self.subTest(law=law, change=broken):
                path = self.work / (stem + '.form')
                source = path.read_text()
                self.assertEqual(source.count(original), 1)
                try:
                    path.write_text(source.replace(original, broken))
                    # A proof-only dependency is checked in the module
                    # that imports it. Keep every real peer in the proposal.
                    root = owner or path
                    ordered = [root, *(m for m in modules if m != root)]
                    self.assemble(ordered, candidate(ordered), f'{law} failed type checking')
                finally:
                    path.write_text(source)


if __name__ == "__main__":
    unittest.main()
