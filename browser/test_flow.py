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
            result = subprocess.run(
                [FORM, "--assembly-set", "--architecture", pin, modules[0], out],
                cwd=self.work, capture_output=True, text=True, timeout=45,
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

    def test_shared_core_is_compared_before_linking(self):
        first = self.source('first', 'checked assembly')
        second = self.source('second', 'checked assembly')
        a = {'Core': first, 'Render': first}
        b = {'Core': second, 'Runtime': second}
        self.assertEqual(set(build.combine(a, b)), {'Core', 'Render', 'Runtime'})
        for wrong in [{'Runtime': second}, dict(b, Render=first)]:
            with self.assertRaisesRegex(SystemExit, 'shared Core'):
                build.combine(a, wrong)
        second.write_bytes(second.read_bytes() + b'!')
        with self.assertRaisesRegex(SystemExit, 'shared Core'):
            build.combine(a, b)

    def test_private_component_rejects_stale_input(self):
        contracts = self.work / 'runtime'
        contracts.mkdir()
        core = self.source('Core', 'system implements Profile\nproc twice x\nx = x + x\nreturn x\nend\n')
        peer = self.source('Peer', 'system implements Profile\nproc answer\nlocal x\nx = call twice 21\nreturn x\nend\n')
        profile = candidate([core, peer]).encode()
        pin = '2:' + hashlib.sha256(profile).hexdigest() + ' Core Peer\n'
        (contracts / 'profile.pin').write_text(pin)
        (contracts / 'Profile.form').write_bytes(profile)
        self.assertEqual(set(build.component(self.work, contracts, self.work / 'ok')), {'Core', 'Peer'})
        # A conventional, correctly hashed runtime-style profile cannot
        # replace the sealed render profile, even when its own flows pass.
        with self.assertRaisesRegex(SystemExit, 'invalid architecture or pin'):
            build.component(self.work, contracts, self.work / 'downgrade', require_contract=True)
        self.assertFalse((self.work / 'downgrade').exists())
        peer.write_text(peer.read_text().replace('21', '22'))
        with self.assertRaisesRegex(SystemExit, 'Form rejected'):
            build.component(self.work, contracts, self.work / 'stale')
        self.assertFalse(list((self.work / 'stale').iterdir()))
        (contracts / 'Profile.form').write_bytes(profile + b'\n')
        with self.assertRaisesRegex(SystemExit, 'invalid architecture or pin'):
            build.component(self.work, contracts, self.work / 'mismatch')
        self.assertFalse((self.work / 'mismatch').exists())

    def test_independent_pixel_contract(self):
        here = pathlib.Path(__file__).resolve().parent
        for name in ('Types', 'RenderModel'):
            self.source(name, (here / (name + '.form')).read_text())
        modules = [self.source(name, (here / (name + '.form')).read_text().replace(
                   'system implements Profile', 'system implements Model'))
                   for name in ('Core', 'Raster')]
        self.assemble(modules, candidate(modules))
        raster = modules[-1]
        body = raster.read_text()
        self.assertIn('x = x * 4\np = load64 d Doc_pixels', body)
        raster.write_text(body.replace('x = x * 4\np = load64 d Doc_pixels',
                                       'x = x * 8\np = load64 d Doc_pixels'))
        # Unlike stale-cut rejection this checks the independent theorem,
        # not the proposal tool: even a new flow now fails admission.
        self.assemble(modules, candidate(modules), 'clippedAddress failed type checking')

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
        for contracts in (build.HERE, build.HERE / 'cascade', build.HERE / 'runtime'):
            with self.subTest(component=contracts.name):
                pin, *names = (contracts / 'profile.pin').read_text().split()
                plan = candidate([build.HERE / (name + '.form') for name in names])
                if contracts != build.HERE / 'runtime':
                    key = pin.split(':')[2]
                    self.assertRegex(key, r'^[0-9a-f]{64}$')
                    plan += f'contract {key}\n'
                self.assertEqual((contracts / 'Profile.form').read_text(), plan)
                self.assertEqual(pin.split(':')[1], hashlib.sha256(plan.encode()).hexdigest())

    def test_render_key_rejects_missing_law_after_repin(self):
        # A new byte digest cannot authorize a smaller mathematical job,
        # even if the affected module still has other valid laws.
        for path in build.HERE.glob('*.form'):
            if path.stem != 'Profile':
                self.source(path.stem, path.read_text())
        for owner, theorem in [(build.HERE, 'blockPlacement'), (build.HERE / 'cascade', 'cascadeWinner')]:
            with self.subTest(theorem=theorem):
                self.check_reduced_profile(owner, theorem)

    def check_reduced_profile(self, owner, theorem):
        pin, *names = (owner / 'profile.pin').read_text().split()
        profile = (owner / 'Profile.form').read_text()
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
            build.component(self.work, contracts, assembly, require_contract=True)
        self.assertFalse(list(assembly.iterdir()))

    def render_modules(self, contracts=build.HERE):
        names = (contracts / 'profile.pin').read_text().split()[1:]
        for path in build.HERE.glob('*.form'):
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
        cascade = self.render_modules(build.HERE / 'cascade')
        mutations = [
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
            ('Raster', 'fillStep', 'p = p + 4', 'p = p + 8'),
            ('Raster', 'coverageBlend', 'alpha = alpha + k', 'alpha = alpha - k'),
            ('Defaults', 'fixedPitch', 'cell = cell - tight', 'cell = cell + tight'),
            ('Defaults', 'gridMeasure', 'width = width + 5000', 'width = width + 500'),
            ('Raster', 'cellChoice', 'index = index - 1', 'index = index - 2'),
            ('Raster', 'cellEdges', 'right = right - left', 'right = right + left'),
            ('Raster', 'glyphAdvance', 'cursor = cursor + space', 'cursor = cursor + font'),
            ('Paint', 'paintVisibility', 'if h <= top goto skip', 'if h < top goto skip'),
            ('Paint', 'bandSource', 'crop = w << 32', 'crop = w << 31'),
            ('Paint', 'bandRadius', 'bound:\nw = crop >> 32', 'bound:\nw = crop >> 31'),
            ('Paint', 'bandEdge', 'offset = offset - cut', 'offset = offset + cut'),
            ('Paint', 'bandBorders', 'b = w - side', 'b = w + side'),
            ('Paint', 'bandInterior', 'span 1 fill', 'span 2 fill'),
            ('Actions', 'hitBounds', 'if x >= w goto loop', 'if x > w goto loop'),
        ]
        for stem, law, original, broken in mutations:
            with self.subTest(law=law):
                path = self.work / (stem + '.form')
                source = path.read_text()
                self.assertEqual(source.count(original), 1)
                try:
                    path.write_text(source.replace(original, broken))
                    owner = cascade if path in cascade else modules
                    self.assemble(owner, candidate(owner), f'{law} failed type checking')
                finally:
                    path.write_text(source)


if __name__ == "__main__":
    unittest.main()
