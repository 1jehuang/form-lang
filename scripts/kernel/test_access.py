"""Exercise access admission on the normal linked supervisor, never a toy map."""
import hashlib
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
BIN = ROOT / '.lake/serverless'


class AccessImage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.elf = BIN / 'form-kernel.elf'
        cls.ledger = BIN / 'form-kernel.work'
        cls.model = cls.work / 'admitted.model'
        cls.quote = cls.work / 'quote'
        # Replay the real evidence once. Never authorize a unit by name alone.
        subprocess.run(['bash', KERNEL / 'check-model.sh', cls.elf, cls.ledger,
                        cls.model, cls.quote], cwd=cls.work, check=True, timeout=1800)
        if cls.model.read_bytes() != (BIN / 'form-kernel.model').read_bytes():
            raise AssertionError('installed supervisor model differs from replay')

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=self.work)
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / 'scripts/kernel'
        self.access = self.src / 'access'
        shutil.copytree(KERNEL / 'access', self.access)
        for name in ('form', 'FormLang', 'bootstrap'):
            (self.root / name).symlink_to(ROOT / name)
        for name in ('Recipes.awk', 'QuoteModel.awk', 'Coverage.awk', 'Task.form', 'Architecture.form'):
            shutil.copyfile(KERNEL / name, self.src / name)
        for row in (self.src / 'Architecture.form').read_text().splitlines():
            if row.startswith('module '):
                path = row.split()[1] + '.form'
                shutil.copyfile(KERNEL / path, self.src / path)
        for path in self.inputs():
            if path.parent == self.src:
                shutil.copyfile(KERNEL / path.name, path)

    def inputs(self):
        for row in (self.access / 'inputs.sha256').read_text().splitlines():
            yield self.root / row.split()[1]

    def gate(self, error=None, *, ledger=None, model=None, quote=None):
        result = subprocess.run(['bash', self.access / 'check.sh', self.elf, ledger or self.ledger,
                                 model or self.model, quote or self.quote], cwd=self.root,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
        self.assertEqual(result.returncode, 1 if error else 0, result.stdout)
        self.assertIn(error or 'units at 0x10000c', result.stdout)
        if not error:
            self.assertRegex(result.stdout, r'scheduler pass, [1-9][0-9]* linked transfers, 256 slots, no repeats')
            self.assertIn('scheduler service under persistent eligibility and cursor continuity', result.stdout)
            self.assertRegex(result.stdout, r'[1-9][0-9]* userOk probes, [1-9][0-9]* callers')
            self.assertIn('prefix RAM integrity', result.stdout)
            self.assertIn('loan protocol including nested shutdown', result.stdout)
            self.assertIn('loan lifetime, fresh and reused pairs, both rings at every modeled store, '
                          '113 linked instructions', result.stdout)
            self.assertIn('7 linked loan writes, carrier cleared at every prefix from tick 3 through 6 '
                          'in both updates', result.stdout)
            self.assertIn('capability arithmetic, scoped tickets', result.stdout)
            self.assertIn('RAM fetch histories and live userOk byte protection', result.stdout)
            self.assertIn('installedOS applied at the same slabs', result.stdout)
            self.assertIn('joinedOS applied at 38 launcher slabs and 263 guest slabs', result.stdout)
            self.assertIn('mappedOS applied to the same launcher and guest; physical issue and tariff '
                          'histories through first refusal', result.stdout)
            self.assertIn('nexusOS applied to the same pair; interleaved owner traces, switch-byte prices, '
                          'first refused offer and two-entry reset witness', result.stdout)
            self.assertIn('orbitOS walks kernel text and data from physical tables, checks two spill '
                          'endpoints and locates first refusal or translation change', result.stdout)
            self.assertIn('same RAM at reset, entry and guard history', result.stdout)
            self.assertIn('byte RAM after load, every unguarded userOk arrival', result.stdout)
            self.assertIn('six window providers, pgLimit through both returns', result.stdout)
            self.assertIn('including ports and frame charges, no site map', result.stdout)
            self.assertIn('unguarded RAM-only entry through first compiled spill, paired least-refusal scan', result.stdout)
            self.assertIn('pgBytes mode/size/range paths, all-byte sweep with CR3, pgWalk, both PTE reads and pgFill with pgTakeUser, pgTake, kAlloc and kZero',
                          result.stdout)
            self.assertIn('seven helper receipts, checked allocator return or reached malformed input, no refill callback',
                          result.stdout)
            self.assertIn('pgTakeUser and its three high checks, charged recycling and wiping, '
                          'low fallback and ordinary OOM', result.stdout)
            self.assertIn('first return at every linked userOk continuation', result.stdout)
            self.assertIn('userOk CALLs, live argument loads, physical push and caller result', result.stdout)
            self.assertIn('Form: checked caller continuations through four branch paths or forwarding RET, including CR3 switch', result.stdout)
            self.assertIn('checked every issue and first changed user byte against same-boot permission history',
                          result.stdout)
            self.assertIn('resident text and both rings after publication on one boot history '
                          'under decoded suffix grants and raw/IRQ contracts', result.stdout)
            self.assertIn('unpaired stable-table cursor derived from lookup, restore, re-entry and handoff',
                          result.stdout)

    def _jt_emit(self, generator, *args, data=None, error=None):
        run = subprocess.run(['awk', '-v', f'src={self.src}', '-f',
                              self.access / (generator + '.awk'), *args],
                             cwd=self.root, input=data, capture_output=True, text=True,
                             env=dict(os.environ, LC_ALL='C'), timeout=60)
        self.assertEqual(run.returncode, int(error is not None), run.stderr)
        if error:
            self.assertIn('guard linkage: ' + error, run.stderr)
        return run.stdout

    def _jt_check(self, unit, failed=None):
        run = subprocess.run([self.root / 'form', '--check', unit + '.form'],
                             cwd=self.root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, timeout=90)
        if failed:
            self.assertGreater(run.returncode, 0, run.stdout)
            self.assertIn(f'declaration {failed} failed type checking', run.stdout)
            self.assertNotRegex(run.stdout.lower(), 'budget|exhausted')
        else:
            self.assertEqual(run.returncode, 0, run.stdout)

    def _jt_imports(self):
        shutil.copyfile(self.src / "Words.form", self.root / "Words.form")
        for path in self.access.glob('*.form'):
            shutil.copyfile(path, self.root / path.name)
        for path in self.quote.glob('*.form'):
            if not path.name.startswith(('BoundPage', 'BoundUnit')):
                shutil.copyfile(path, self.root / path.name)

    def test_linked_guard_receipts(self):
        self._jt_imports()
        profile = self.src / 'Architecture.form'
        source = self.src / 'Supervisor.form'
        original = source.read_text()
        self.addCleanup(source.write_text, original)
        call = 'ok = call userOk source chunk 0'
        guard = 'if ok == 0 goto failed'
        pair = call + '\n' + guard
        self.assertEqual(original.count(pair), 1)
        model = self.root / 'guard.model'
        text = self.model.read_text()
        model.write_text(text)

        def link(error=None):
            return self._jt_emit('GuardLink', profile, self.ledger, model, error=error)

        sites = link()
        rows = [line.split() for line in sites.splitlines() if line.split()[1] == 'userText']
        slot, = [r[0] for r in rows if r[3] == 'S']
        target, = [r[0] for r in rows if r[3] == 'C']
        page = max(int(p[9:-5]) for p in (self.quote / 'pages').read_text().splitlines()
                   if int(p[9:-5]) <= int(slot))
        name = f'BoundPage{page}.form'
        shutil.copyfile(self.quote / name, self.root / name)

        def image(records, failed=None):
            inventory = (self.quote / 'pages', self.quote / 'expected', model)
            self._jt_emit('SweepLink', profile, self.ledger, *inventory)
            (self.root / 'guard.sites').write_text(records)
            self._jt_emit('GuardImage', *inventory, 'guard.sites')
            unit = f'SweepImage{page}'
            self.assertIn('theorem giSite' + slot + ' ', (self.root / (unit + '.form')).read_text())
            self._jt_check(unit, failed)

        image(sites)
        for change, error in [
                (pair.replace('source', 'dst'), slot + ' expected S r 16'),
                (call + '\ngoto failed', 'userText guard'),
                (pair.replace('==', '!='), 'userText expected row'),
                ('ok = 1\n' + guard, 'userText row')]:
            with self.subTest(change=change):
                source.write_text(original.replace(pair, change))
                link(error)
        source.write_text(original)
        records = {r.split()[1]: r for r in text.splitlines() if r.startswith('site ')}
        row = records[target].split()
        row[5] = format(int(row[5], 16) + 1, 'x')
        model.write_text(text.replace(records[target], ' '.join(row)))
        link(target + ' expected C c')

        # Move from source to dst in source, model operand AND observed encoding.
        # giBytes must now pass. Only the original admitted page exposes the lie.
        source.write_text(original.replace(pair, pair.replace('source', 'dst')))
        row = records[slot].split()
        self.assertEqual((row[5], row[7]), ('8', '488b7df8'))
        row[5], row[7] = '10', '488b7df0'
        model.write_text(text.replace(records[slot], ' '.join(row)))
        image(link(), 'giSite' + slot)

    def test_adjacent_calls(self):
        # Derive the cuts from checked opcodes and page boundaries, not
        # from the proof generator's choice of suffixes.
        self._jt_imports()
        pages = set()
        for path in self.quote.glob('Bound*.form'):
            if path.name.startswith(('BoundUnit', 'BoundPage')):
                shutil.copyfile(path, self.root / path.name)
            if path.name.startswith('BoundPage'):
                for line in path.read_text().splitlines():
                    if line.startswith('def imPage'):
                        pages.add(int(line.split()[1].removeprefix('imPage')))
        with self.model.open() as source:
            ops = [line.split()[3] for line in source if line.startswith('site ')]
        pairs = [i for i in range(1, len(ops)) if ops[i - 1] == ops[i] == 'C' and i not in pages]
        self.assertTrue(pairs)
        self._jt_emit('Grammar', self.model, self.quote / 'units')
        tails = {}
        for path in self.root.glob('Grammar[0-9]*.form'):
            for line in path.read_text().splitlines():
                if not line.startswith('theorem vrTail'):
                    continue
                at = int(line.split()[1].removeprefix('vrTail'))
                self.assertNotIn(at, tails)
                tails[at] = path
                end = min(p for p in pages | {len(ops)} if p > at)
                claim, proof = line.split(' := ')
                self.assertTrue(claim.rsplit(' (vpMark ', 2)[0].endswith(f' ib{end - at:02x}'))
                self.assertTrue(proof.startswith('(vpNormal (ioCc '))
        self.assertEqual(sorted(tails), pairs)

        # Check a real page, including its suffix, through the production
        # slicer and Form. The slicer must refuse a missing required cut.
        at = pairs[-1]
        page = max(p for p in pages if p < at)
        path = tails[at]
        unit = path.stem.removeprefix('Grammar')
        (self.root / f'Evidence{unit}.form').write_text(f'import Grammar{unit}\n')
        cmd = ['awk', '-v', 'root=provider', '-v', f'id={unit}',
               '-v', f'required=vrPage{page} vrTail{at}', '-f', self.access / 'Cut.awk']
        imports = subprocess.check_output(cmd, text=True, cwd=self.root, timeout=60)
        (self.root / 'CallPage.form').write_text(imports)
        self._jt_check('CallPage')
        lines = path.read_text().splitlines(keepends=True)
        path.write_text(''.join(s for s in lines if not s.startswith(f'theorem vrTail{at} ')))
        bad = subprocess.run(cmd, text=True, cwd=self.root, timeout=60, capture_output=True)
        self.assertEqual(bad.returncode, 1)
        self.assertEqual(bad.stderr.strip(), f'kernel application: missing vrTail{at}')

    def test_linked_elf_receipts(self):
        self._jt_imports()
        sizes = sorted(self.root.glob('BoundSize*.form'))

        def extent(failed=None):
            proof = self._jt_emit('ElfExtent', self.quote / 'units', *sizes)
            (self.root / 'ElfExtent.form').write_text(proof)
            self._jt_check('ElfExtent', failed)

        extent()
        # Regenerate the arithmetic witness with a stale total, not just stale syntax.
        size = self.root / 'BoundSize1.form'
        before = size.read_text()
        line = next(r for r in before.splitlines() if r.startswith('def octets0 '))
        size.write_text(before.replace(line, line.replace(':= ', ':= (add ib01 ') + ')'))
        extent('geExtent')
        size.write_text(before)

        original = self.elf.read_bytes()
        # ELF32 e_entry, then executable PT_LOAD p_filesz.
        for offset in (None, 24, 52 + 32 + 16, 52 + 3 * 32 + 20):
            with self.subTest(offset=offset):
                data = bytearray(original)
                if offset is not None:
                    data[offset] ^= 1
                dump = subprocess.check_output(['od', '-An', '-v', '-tx1', '-N', '524376'],
                                               input=data, timeout=10)
                proof = self._jt_emit('ElfPayload', data=dump.decode('ascii'))
                (self.root / 'ElfPayload.form').write_text(proof)
                self._jt_check('ElfPayload', 'geHeaders' if offset is not None else None)

    def test_direct_returns(self):
        self._jt_imports()
        for src in self.inputs():
            shutil.copyfile(src, self.root / src.name)
        rows = self._jt_emit('GuardLink', self.src / 'Architecture.form', self.ledger, self.model)
        model = [l.split() for l in self.model.read_text().splitlines() if l.startswith('site ')]
        target = next(int(x[1]) for x in model if x[8] == 'userOk')
        sites = [x[1] for x in model if x[3] == 'C' and int(x[5], 16) == target]
        self.assertGreater(len(sites), 0)
        source = self.root / 'guard.sites'

        def book(text, error=None):
            source.write_text(text)
            p = subprocess.run(['awk', '-v', f'probes={len(sites)}', '-f', self.access / 'Returns.awk',
                                self.model, source], cwd=self.root, text=True, capture_output=True,
                               env=dict(os.environ, LC_ALL='C'), timeout=60)
            self.assertEqual(p.returncode, int(error is not None), p.stderr)
            if error:
                self.assertIn('guard returns: ' + error, p.stderr)
            return p.stdout

        original = book(rows)
        self.assertEqual([x.split()[1][4:] for x in original.splitlines() if x.startswith('def jjPc')], sites)
        a = sites[0]
        first = next(x for x in rows.splitlines(True) if x.startswith(a + ' '))
        book(rows.replace(first, ''), 'incomplete inventory')
        book(rows.replace(first, first + first), 'guard order')
        proof_source = self.root / 'JettyDirect.form'
        (self.root / 'Evidence0.form').write_text('import JettyDirect\n')

        def check(data, failed=None):
            proof_source.write_text(data)
            proof = self._jt_emit('Cut', '-v', 'root=provider', '-v', 'id=0', '-v', 'required=jjVerified')
            (self.root / 'Returns.form').write_text(proof)
            self._jt_check('Returns', failed)

        check(original)
        # Changing a linked origin with this CALL's arithmetic witness
        # must not establish that its successor is a valid first exit.
        check(original.replace(
            f'def jjPc{a} : N := ', f'def jjPc{a} : N := n1 '), f'jjCheck{a}')

    def test_measured_call(self):
        self._jt_imports()
        for src in self.inputs():
            shutil.copyfile(src, self.root / src.name)
        rows = self._jt_emit('GuardLink', self.src / 'Architecture.form', self.ledger, self.model)
        slots = [r.split() for r in rows.splitlines() if r.split()[1] == 'userText']
        self.assertEqual(''.join(x[3] for x in slots), 'SVZCmkcDI')
        start, branch = slots[0][0], slots[-1][0]
        pages = self.quote / 'pages'
        unit = str(max(int(p[9:-5]) for p in pages.read_text().splitlines()
                       if int(p[9:-5]) <= int(start)))
        # Generate the complete book, then slice one actual proof.
        for name in pages.read_text().splitlines():
            (self.root / name).symlink_to(self.quote / name)
        name = 'BoundUnit' + unit + '.form'
        shutil.copyfile(self.quote / name, self.root / name)
        (self.root / 'guard.sites').write_text(rows)
        model = [r.split() for r in self.model.read_text().splitlines() if r.startswith('site ')]
        target = next(int(x[1]) for x in model if x[8] == 'userOk')
        count = sum(x[3] == 'C' and int(x[5], 16) == target for x in model)
        switches = ('-v', f'probes={count}')
        direct = self._jt_emit('Returns', *switches, self.model, 'guard.sites')
        (self.root / 'JettyDirect.form').write_text(direct)
        self._jt_emit('Jade', *switches, pages, self.quote / 'expected', self.model, 'guard.sites')
        job = 'Jewel' + unit

        def check(error=None):
            proof = self._jt_emit('Cut', '-v', 'root=jewel', '-v', 'id=' + unit)
            (self.root / (job + '.form')).write_text(proof)
            self._jt_check(job, error)

        check()
        # Another slot and an adjacent branch target are both valid
        # instructions but cannot be obtained from the measured slab.
        path = self.root / ('JadeProof' + unit + '.form')
        before = path.read_text()
        for pc, old, new in ((start, 'ibf8', 'ibf0'), (branch, 'iba5', 'iba6')):
            line, = (r for r in before.splitlines() if r.startswith('def jmOp' + pc + ' '))
            self.assertEqual(line.count(old), 1)
            path.write_text(before.replace(line, line.replace(old, new)))
            check('jmCut' + pc)
        path.write_text(before)

        # Move all PCs sharing the first high part. Within the same
        # 4 KiB the distances still agree. The first page that crosses
        # the boundary must fail against the measured instruction bytes.
        digits = self.root / 'JadeDigits.form'
        original = digits.read_text()
        starts = [int(line.split()[1][6:]) for line in before.splitlines()
                  if line.startswith('theorem jmPage')]
        self.assertEqual(starts[0], int(unit))
        high = int(model[starts[0]][2], 16) >> 12
        crossing = next(a for a, b in zip(starts, starts[1:])
                        if int(model[b][2], 16) >> 12 != high)
        head = f'def jmHi{high} : N := '
        self.assertEqual(original.count(head), 1)
        self.assertGreater(original.count(f'jmHi{high})'), 1)
        digits.write_text(original.replace(head, head + 'n1 '))
        check('jmPage' + str(crossing))
        digits.write_text(original)

        # Move an ordinal throughout *both* the book and route evidence.
        # Names and references still match; the proved instruction counts
        # must nevertheless fail at the actual use (one per path shape).
        route = (self.root / 'JavelinSet.form').read_text().splitlines()

        def links(error=None):
            proof = self._jt_emit('Cut', '-v', 'root=routes', '-v', 'required=jvCovered')
            (self.root / 'Routes.form').write_text(proof)
            self._jt_check('Routes', error)

        links()
        guard = [r.split() for r in rows.splitlines()]
        for proc, op in [('userText', 'k'), ('fsMeta', 'k'), ('cloneCall', 'C'),
                         ('ptySet', 'H'), ('pollBuffer', 'y')]:
            with self.subTest(consumer=proc):
                pos = [r[0] for r in guard if r[1] == proc and r[3] == op][-1]
                numeral = 'jmN' + pos
                head = f'def {numeral} : N := '
                self.assertEqual(original.count(head), 1)
                row, = (r for r in route if r.startswith('theorem jvp') and
                        numeral in r.replace('(', ' ').replace(')', ' ').split())
                digits.write_text(original.replace(head, head + 'n1 '))
                links(row.split()[1])
        digits.write_text(original)

    def test_measured_switch(self):
        self._jt_imports()
        for src in self.inputs():
            shutil.copyfile(src, self.root / src.name)
        name = 'BoundUnit402.form'
        shutil.copyfile(self.quote / name, self.root / name)
        page = self.root / 'BoundPage402.form'
        original = (self.quote / page.name).read_text()
        line, = (l for l in original.splitlines() if l.startswith('def imPage434 '))
        (self.root / 'Evidence0.form').write_text('import JunctionLocal\n')

        def switch(data, error=None):
            page.write_text(data)
            proof = self._jt_emit('Cut', '-v', 'root=provider', '-v', 'id=0', '-v', 'required=jqLocal402')
            (self.root / 'Switch.form').write_text(proof)
            self._jt_check('Switch', error)

        switch(original)
        # Exchange MOV to/from CR3, change the register, or change its RET.
        move = '(ic0f (ic22 (icdf (nil))))) (sePush (seRaw me_t (icc3'
        self.assertEqual(line.count(move), 1)
        for old, new in [('ic22', 'ic20'), ('icdf', 'icde'), ('icc3', 'icc2')]:
            with self.subTest(byte=old):
                mutated = line.replace(move, move.replace(old, new))
                switch(original.replace(line, mutated), 'jqAt402')

    def _measured_guest(self):
        self._jt_imports()
        for src in self.inputs():
            shutil.copyfile(src, self.root / src.name)
        for f in self.quote.glob('BoundPage*.form'):
            (self.root / f.name).symlink_to(f)
        dump = subprocess.check_output(['od', '-An', '-v', '-tx1', '-N', '524376', self.elf], timeout=10)
        payload = self._jt_emit('ElfPayload', data=dump.decode('ascii'))
        data = self.root / 'ElfPayload.form'
        data.write_text(payload)
        self._jt_emit('Grammar', self.model, self.quote / 'units')

        return data, payload

    def test_mapped_implementation(self):
        self._measured_guest()
        # Use the actual issuer, reset projection, and reference interrupt
        # policy, not just symbolic wiring. Include every proof dependency.
        (self.root / 'Evidence0.form').write_text(
            'import MastSeen\nimport MarchProof\nimport MuseStep\n')

        def verify(failed=None):
            proof = self._jt_emit('Cut', '-v', 'root=provider', '-v', 'id=0',
                                  '-v', 'required=msSeen mkLaw muOne')
            (self.root / 'Mapped.form').write_text(proof)
            self._jt_check('Mapped', failed)

        verify()
        for module, old, wrong, failed in [
                ('MastBase', '=> w four', '=> w two', 'msrSlot'),
                ('MirrorBase', 'spstate r m w', 'spstate r m r', 'mdcBoth'),
                ('MirrorBase', '=> p c', '=> p x', 'mdFull'),
                ('MuseBase', '(r w : SpMap) => no', '(r w : SpMap) => yes', 'muOp')]:
            with self.subTest(declaration=failed):
                path = self.root / (module + '.form')
                original = path.read_text()
                self.assertEqual(original.count(old), 1)
                try:
                    path.write_text(original.replace(old, wrong))
                    verify(failed)
                finally:
                    path.write_text(original)

    def test_switch_implementation(self):
        self._measured_guest()
        # The normal publisher's complete dispatch proof. Mutate the
        # weave, observer and charged implementation, never the theorem.
        def verify(failed=None):
            proof = self._jt_emit('Cut', '-v', 'root=node')
            (self.root / 'Node.form').write_text(proof)
            self._jt_check('Node', failed)

        verify()
        for module, old, wrong, failed in [
                ('NauticBase', 'cons j (cons k (tail p))', 'cons k (cons k (tail p))', 'ntCount'),
                ('NauticBase', '(nsOnly k)', '(nsOnly j)', 'ntCount'),
                ('NestRun', '(nsRecord x t h) h', 'h (nsRecord x t h)', 'nsHere'),
                ('NoriaBase', '(p i)) r', 'zero) r', 'nrPlus')]:
            with self.subTest(module=module, change=wrong):
                path = self.root / (module + '.form')
                original = path.read_text()
                self.assertEqual(original.count(old), 1)
                try:
                    path.write_text(original.replace(old, wrong))
                    verify(failed)
                finally:
                    path.write_text(original)

    def test_paging_implementation(self):
        self._measured_guest()
        # Full normal cuts, changing only the physical walk or its
        # transition checker. No replacement of inputs by opaque terms.
        def verify(job, failed=None):
            proof = self._jt_emit('Cut', '-v', 'root=' + job.lower())
            (self.root / (job + '.form')).write_text(proof)
            self._jt_check(job, failed)

        verify('Optic')
        verify('Onset')
        for job, module, old, wrong, failed in [
                ('Optic', 'OrbitBase', '0x200', '0x201', 'obFanPos'),
                ('Optic', 'OrderBase', '0x100', '0x101', 'odpTop'),
                ('Optic', 'OwlBase', '=> beq (bit0 (half (half t))) one', '=> yes', 'owlSplit'),
                ('Onset', 'OakBase', '(srLoad u d eight)', '(srLoad m d eight)', 'okByte'),
                ('Onset', 'OakBase', '(rzCell b i)', '(rzCell b (succ i))', 'okRowMiss'),
                ('Onset', 'OakBase', '=> andB (f d) b', '=> (f d)', 'okListMiss')]:
            with self.subTest(module=module, change=wrong):
                path = self.root / (module + '.form')
                original = path.read_text()
                self.assertEqual(original.count(old), 1)
                try:
                    path.write_text(original.replace(old, wrong))
                    verify(job, failed)
                finally:
                    path.write_text(original)

    def test_cache_implementation(self):
        self._measured_guest()
        # Exercise the cold-cache execution and the actual purge mask on
        # the ordinary proof closures, not a synthetic observation.
        def verify(job, failed=None):
            proof = self._jt_emit('Cut', '-v', 'root=' + job.lower())
            (self.root / (job + '.form')).write_text(proof)
            self._jt_check(job, failed)

        verify('Pageant')
        verify('Purge')
        for job, module, old, wrong, failed in [
                ('Pageant', 'PineBase', 'orB (kill k p) (drop k p)', 'drop k p', 'peClear'),
                ('Pageant', 'PineBase', '(word n p) zero', '(word (succ n) p) zero', 'peBorn'),
                ('Pageant', 'PineBase', '(succ c) c', 'c c', 'pePrice'),
                ('Pageant', 'PrismBase', 'spMore x b', 'spMore y b', 'prAppendEq'),
                ('Pageant', 'PulseBase', '(succ n) n) i', '(succ n) (succ n)) i', 'plFirstLaw'),
                ('Purge', 'PivotBase', '(notB irq)', 'yes', 'pvDone'),
                ('Purge', 'PivotBase', '=> r four', '=> r zero', 'pvpSite'),
                ('Purge', 'PivotBase', '(beq (aiBase arg) p)', 'yes', 'pvAt')]:
            with self.subTest(module=module, change=wrong):
                path = self.root / (module + '.form')
                original = path.read_text()
                self.assertEqual(original.count(old), 1)
                try:
                    path.write_text(original.replace(old, wrong))
                    verify(job, failed)
                finally:
                    path.write_text(original)

    def test_loaded_byte_domain(self):
        data, payload = self._measured_guest()
        # Reuse the measured ELF certificate. The proof must fail if the
        # loader's byte stream can actually introduce the value 256.
        (self.root / 'Evidence0.form').write_text('import HullData\n')

        def verify(failed=None):
            proof = self._jt_emit('Cut', '-v', 'root=provider', '-v', 'id=0', '-v', 'required=hcOkgeH')
            (self.root / 'Header.form').write_text(proof)
            self._jt_check('Header', failed)

        verify()
        head = 'def geH : NList := eh7f '
        self.assertEqual(payload.count(head), 1)
        data.write_text(payload.replace(head, 'def geH : NList := cons n256 '))
        verify('hcOkgeH')

    def test_launcher_identity(self):
        # Keep the guest intact. None of these changes to its independently
        # measured counterpart may make it as far as proof application.
        self.elf = Path(shutil.copyfile(self.elf, self.root / self.elf.name))
        for suffix in ('', '.host.work', '.host.model'):
            name = 'form-kernel' + suffix
            shutil.copyfile(BIN / name, self.root / name)
        for suffix in ('', '.host.work', '.host.model'):
            with self.subTest(suffix=suffix):
                path = self.root / ('form-kernel' + suffix)
                before = path.read_bytes()
                path.unlink()
                self.gate('missing launcher evidence')
                path.write_bytes(before.replace(b'text 401000 ', b'text 401001 ', 1)
                                 if suffix == '.host.model' else before + b'x')
                self.gate('wrong launcher or origin')
                path.write_bytes(before)

    def test_measured_loader(self):
        self._jt_imports()
        for src in self.inputs():
            shutil.copyfile(src, self.root / src.name)
        host = BIN / 'form-kernel'
        model = BIN / 'form-kernel.host.model'
        work = BIN / 'form-kernel.host.work'
        target = self.root / 'launcher'
        target.mkdir()
        subprocess.run(['objcopy', '-O', 'binary', '--only-section=.text', '--', host, 'text'],
                       cwd=target, check=True, timeout=20)
        raw = subprocess.check_output(['od', '-An', '-v', '-tx1', 'text'], cwd=target, timeout=20)
        subprocess.run(['awk', '-v', 'skip=0', '-v', f'recipes={ROOT / "bootstrap/host.txt"}',
                        '-v', f'ledger={work}', '-v', 'probe=0', '-f', self.src / 'Recipes.awk',
                        '-f', self.src / 'QuoteModel.awk', model, '-'], input=raw, cwd=target,
                       env=dict(os.environ, LC_ALL='C'), check=True, timeout=60)
        subprocess.run(['awk', '-f', self.src / 'Coverage.awk', 'pages', model], cwd=target,
                       stdout=subprocess.DEVNULL, env=dict(os.environ, LC_ALL='C'), check=True, timeout=60)
        self._jt_emit('Host', target / 'units', model, *sorted(target.glob('BoundPage*.form')),
                      *sorted(target.glob('BoundUnit*.form')), target / 'BoundWhole.form',
                      *sorted(target.glob('BoundSize*.form')), target / 'BoundDigits.form')
        selected = self.root / 'HostSelected.form'
        original = selected.read_text()

        def prove(error=None):
            proof = self._jt_emit('Cut', '-v', 'root=launch')
            (self.root / 'Launch.form').write_text(proof)
            self._jt_check('Launch', error)

        prove()
        # Keep the slab locations, widths and types fixed. Change only
        # bytes used by the actual execution proof, including the three
        # RAWs, the success check, both backwards transfers and the result.
        for i, old, new in ((7261, 'icd1', 'icd2'), (7262, 'ica4', 'ica5'), (7263, 'icc3', 'icc2'),
                            (7664, 'ibd8', 'ibd0'), (7668, 'ibcb', 'ibcc'), (7695, 'ib0f', 'ib0e'),
                            (7709, 'ib72', 'ib73'), (7710, 'ib01', 'ib00')):
            with self.subTest(site=i):
                row, = (x for x in original.splitlines() if x.startswith(f'def lmOp{i} '))
                self.assertEqual(row.count(old), 1)
                selected.write_text(original.replace(row, row.replace(old, new)))
                prove('lmCode' if i < 7264 else f'lmExec{i}')

    def test_current(self):
        self.gate()

    def test_missing_loan_window(self):
        # The byte proofs, both runs and even the window theorem still exist.
        # Omitting the window from the checked inventory must block admission.
        generator = self.access / 'LoanLink.awk'
        before = generator.read_text()
        receipt = 'print "lqWindow" n > (run ".roots")'
        self.assertEqual(before.count(receipt), 1)
        generator.write_text(before.replace(receipt, 'if (n != 28) ' + receipt))
        self.gate('missing loan execution proof lqWindow28')

    def test_missing_policy(self):
        profile = self.src / 'Architecture.form'
        before = profile.read_text()
        for row in ('resource fxTime 1 read 0x10 userOk probe',
                    'cut localPair init JLPi p a b style flags out',
                    'step loanDrop LqDrop lqDrop', 'flow localShutdown PLS2', 'flow userOk P_userOk'):
            with self.subTest(row=row):
                self.assertEqual(before.count(row + '\n'), 1)
                profile.write_text(before.replace(row + '\n', ''))
                self.gate('invariant admission')

    def test_scheduler_binding(self):
        task = self.src / 'Task.form'
        original = task.read_text()
        for name in ('ScheduleFlow', 'TaskFlow', 'HandoffLaw'):
            with self.subTest(name=name):
                row = f'import {name}\n'
                self.assertEqual(original.count(row), 1)
                task.write_text(original.replace(row, ''))
                self.gate('missing live scheduler binding')
        task.write_text(original)

    def test_scheduler_edges(self):
        # Challenge the transfer check itself with the real, already accepted
        # pages. No mutant here is an alternate input to publication.
        src = self.src / 'Architecture.form'
        work = self.root / 'work'
        model = self.root / 'model'
        work.write_bytes(self.ledger.read_bytes())
        model.write_bytes(self.model.read_bytes())
        directory = self.root / 'edges'
        shutil.copytree(self.quote, directory)
        shutil.copyfile(self.access / 'SweepSite.form', directory / 'SweepSite.form')

        def emit(error=None):
            run = subprocess.run(['awk', '-f', self.access / 'SweepLink.awk', src, work,
                                  'pages', 'expected', model], cwd=directory,
                                 text=True, capture_output=True, timeout=30)
            self.assertEqual(run.returncode, 1 if error else 0, run.stderr)
            if error:
                self.assertIn('scheduler linkage: ' + error, run.stderr)

        emit()
        units = (directory / 'sweep.units').read_text().splitlines()
        self.assertTrue(units)
        # Locate the actual transfer by role, not a layout-specific PC.
        handoffs, roots, lookups = [], [], []
        text = model.read_text().splitlines()
        sites = {int(row.split()[1]): row for row in text if row.startswith('site ')}
        for unit in units:
            lines = (directory / (unit + '.form')).read_text().splitlines()
            for n, row in enumerate(lines):
                if not row.startswith('# site '):
                    continue
                fields = row.split()
                source = int(fields[2])
                edge = (unit, source, int(fields[4]), lines[n + 1].split()[1])
                if row.endswith(' taskHandoff'):
                    handoffs.append(edge)
                if row.endswith(' kRoot'):
                    roots.append(edge)
                if sites[source].split()[8] == 'taskAt':
                    lookups.append(edge)
        self.assertEqual((len(handoffs), len(roots), len(lookups)), (1, 1, 1))
        unit, site, target, law = handoffs[0]
        self.assertTrue(law.startswith('sqEncoded'))

        def check(bad=False):
            result = subprocess.run([ROOT / 'form', '--check', unit + '.form'], cwd=directory,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, timeout=90)
            if bad:
                self.assertGreater(result.returncode, 0, result.stdout)
                self.assertIn(f'declaration {law} failed type checking', result.stdout)
                self.assertNotRegex(result.stdout.lower(), 'budget exceeded|exhausted|out of fuel')
            else:
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn(f'checked {law} by term', result.stdout)

        def change(file, old, new, error):
            original = file.read_text()
            self.assertEqual(original.count(old), 1, old)
            file.write_text(original.replace(old, new))
            try:
                emit(error)
                if not error:
                    check(bad=True)
            finally:
                file.write_text(original)

        check()
        change(src, 'cut taskSchedule next JTSn frame i remaining now',
               'cut taskSchedule next JTSn frame i now remaining', 'wrong schedule cut next')
        change(src, 'flow taskSelf PTS taskMap', 'flow taskSelf PTS arena',
               'wrong schedule flow taskSelf')
        change(src, 'flow taskHandoff arena bootRoot : j1 x1', 'flow taskHandoff arena bootRoot : j1 x2',
               'wrong schedule flow taskHandoff')
        change(src, 'cut taskHandoff again P_taskHandoff i', 'cut taskHandoff again P_taskHandoff frame',
               'wrong schedule cut again')
        change(src, 'cut taskHandoff again P_taskHandoff i\n', '', 'incomplete guest or call inventory')
        change(work, 'call=taskHandoff ', 'call=taskSave ', 'incomplete guest or call inventory')
        call = sites[site]
        parts = call.split()
        parts[5] = format(target + 1, 'x')
        change(model, call, ' '.join(parts), f'wrong target at {site}')
        # Same ordinal, operation, price and control graph. Shifting the
        # address by one instead must fail at the equality over the page.
        for (unit, site, target, law), owner in ((handoffs[0], 'taskHandoff'),
                                                 (roots[0], '@raw'), (lookups[0], 'taskAt')):
            with self.subTest(owner=owner):
                entry = sites[target]
                parts = entry.split()
                self.assertEqual(parts[8], owner)
                if owner == '@raw':
                    export = f'raw kRoot module=1 pc={parts[9]}'
                    change(work, export, f'raw kRoot module=1 pc={int(parts[9]) + 1}',
                           f'wrong target at {site}')
                parts[2] = format(int(parts[2], 16) + 1, 'x')
                change(model, entry, ' '.join(parts), None)
                emit()
                check()

    def test_loan_sites(self):
        # Work, operand and byte evidence are independent. Find the clear
        # by its source role so changes elsewhere can relocate both procs.
        directory = self.root / 'loan'
        shutil.copytree(self.quote, directory)
        for source in [*self.inputs(), *self.access.glob('*.form')]:
            shutil.copyfile(source, directory / source.name)
        work = self.root / 'loan.work'
        model = self.root / 'loan.model'
        ledger = self.ledger.read_text()
        image = self.model.read_text()
        work.write_text(ledger)
        model.write_text(image)

        def emit(error=None):
            run = subprocess.run(['awk', '-f', self.access / 'LoanLink.awk', self.src / 'Architecture.form',
                                  work, 'pages', 'expected', model], cwd=directory, text=True,
                                 capture_output=True, timeout=30)
            self.assertEqual(run.returncode, int(bool(error)), run.stderr)
            if error:
                self.assertIn('loan linkage: ' + error, run.stderr)

        emit()
        sites = [row for row in image.splitlines() if row.startswith('site ') and
                 row.split()[8] in ('loanTake', 'loanDrop')]
        self.assertEqual(len(sites), 113)
        units = (directory / 'loan.units').read_text().splitlines()
        roots = {u: (directory / (u + '.roots')).read_text().splitlines() for u in units}
        expected = [f'lq{key}{i}' for i in range(1, 114) for key in ('Encoded', 'Site')]
        self.assertEqual([r for u in units for r in roots[u]], expected)
        runs = (directory / 'loan.runs').read_text().splitlines()
        proofs = {u: (directory / (u + '.form.roots')).read_text().splitlines() for u in runs}
        stores = [(i, site) for i, site in enumerate(sites, 1) if ' u h ' in site]
        self.assertEqual(len(stores), 7)
        self.assertCountEqual([r for u in runs for r in proofs[u]],
                              [f'lqRun{i}' for i, site in stores] +
                              [f'lqWindow{i}' for i, site in stores if site.endswith(' 7')])

        def reject(path, law):
            bad = subprocess.run([ROOT / 'form', '--check', path.name], cwd=directory,
                                 text=True, capture_output=True, timeout=90)
            self.assertEqual(bad.returncode, 1, bad.stdout)
            self.assertIn(f'declaration {law} failed type checking', bad.stderr + bad.stdout)

        for owner in ('loanTake', 'loanDrop'):
            with self.subTest(owner=owner):
                clear, = (s for s in sites if s.endswith(f' {owner} 7') and ' u h ' in s)
                index = sites.index(clear)
                update = sites[index + 3]
                self.assertTrue(update.endswith(f' {owner} 8') and ' u h ' in update)
                # Move the count's frame slot by one throughout the claimed
                # row and its witnesses, leaving the linked instruction alone.
                law = f'lqRun{index + 4}'
                path, = (directory / (u + '.form') for u in runs if law in proofs[u])
                source = path.read_text()
                start = source.index(f'theorem {law} :')
                end = source.index('\ntheorem ', start)
                row = source[start:end]
                slot = row.splitlines()[0].split(' yes ')[1].split()[0]
                moved = f'ib{int(slot[2:], 16) + 1:02x}'
                path.write_text(source[:start] + row.replace(slot, moved) + source[end:])
                reject(path, law)
                path.write_text(source)
                for field, error in ((5, 'wrong operand'), (7, None)):
                    parts = clear.split()
                    parts[field] = update.split()[field]
                    model.write_text(image.replace(clear, ' '.join(parts)))
                    emit(error)
                    if not error:
                        # The work and operands still say clear, but the
                        # bytes now target the count. Form itself must fail.
                        law = f'lqEncoded{index + 1}'
                        unit, = (u for u in units if law in roots[u])
                        reject(directory / (unit + '.form'), law)
        model.write_text(image)
        before, after = ledger.split('work loanDrop ', 1)
        clear = 'row 7 instructions=3 next=8 ops=kcu effects=rih\n'
        self.assertIn(clear, after)
        work.write_text(before + 'work loanDrop ' + after.replace(clear, '', 1))
        emit('unexpected work')

    def test_header(self):
        stale = self.root / 'stale'
        stale.write_bytes(self.ledger.read_bytes() + b'\n')
        self.gate('wrong supervisor or origin', ledger=stale)
        stale.write_bytes(self.model.read_bytes().replace(b'text 10000c ', b'text 100000 ', 1))
        self.gate('wrong supervisor or origin', model=stale)

    def test_stale_quote(self):
        quote = self.root / 'other'
        shutil.copytree(self.quote, quote)
        for name in ('BoundPage0.form', 'BoundUnit0.form', 'BoundSize1.form', 'units', 'BoundWhole.form'):
            with self.subTest(file=name):
                target = quote / name
                target.write_bytes(target.read_bytes() + b'\n')
                self.gate('access evidence differs from checked supervisor', quote=quote)
                shutil.copyfile(self.quote / name, target)

    def test_repinned_floor(self):
        # Change the procedure AND its flow, refreshing the access input list.
        # Even an approved change must meet the independent limit contract.
        for name in ('Pages.form', 'FaultFlow.form'):
            path = self.src / name
            path.write_text(path.read_text().replace('0x400000', '0x200000', 1))
            self.assertNotEqual(path.read_bytes(), (KERNEL / name).read_bytes())
        self.repin()
        self.gate('declaration ahShape failed type checking')

    def test_repinned_caller(self):
        # Keep the procedure, its continuation and the local hashes coherent.
        # The companion client root must still reject clearing the extra byte.
        for name, old, new in (
                ('Platform.form', 'call kZero out 390', 'call kZero out 391'),
                ('PlatformFlow.form', 'clear dst size (fun (ignored : V) =>',
                 'clear dst (lit 0x187) (fun (ignored : V) =>')):
            path = self.src / name
            text = path.read_text()
            self.assertIn(old, text)
            path.write_text(text.replace(old, new))
        self.repin()
        self.gate('declaration xuSafe failed type checking')

    def repin(self):
        manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' +
                           str(p.relative_to(self.root)) + '\n' for p in self.inputs())
        (self.access / 'inputs.sha256').write_text(manifest)

    def test_missing_feedback(self):
        proof = self.access / 'CursorService.form'
        original = proof.read_text()
        self.assertEqual(original.count('theorem cvPassBound '), 1)
        proof.write_text(original.replace('theorem cvPassBound ', 'theorem unrelatedCursor '))
        self.gate('missing access proof cvPassBound')

    def test_composition(self):
        script = self.access / 'Install.awk'
        original = script.read_text()
        # Keep the expected leaf indices explicit when swapping the first
        # two receipts. With implicit indices, the wrong tree elaborates
        # and comparison of the two whole linked programs can exhaust the
        # checker before reaching the bad leaf. Require a type error here.
        second = (self.quote / 'units').read_text().splitlines()[1]
        self.assertRegex(second, r'^BoundUnit[1-9][0-9]*\.form$')
        j = second[len('BoundUnit'):-len('.form')]
        swap = (f'body=substr(line,3); sub("slabMerge m0 m{j}[)]", '
                f'"@slabMerge u0 u{j} sites0 octets0 sites{j} octets{j} m{j} m0)", body)')
        for old, new, failure in (
                ('theorem admittedAccess', 'theorem unrelated', 'missing access proof admittedAccess'),
                ('theorem admittedLoans', 'theorem unrelated', 'missing access proof admittedLoans'),
                ('i=(image?2:1);i<=count;i++) printf " m%s",start[i]', 'i=(image?2:1);i<=count;i++) printf " m%s",start[!loans && i<=2 ? 3-i : i]',
                 'declaration admittedAccess failed type checking'),
                ('body=substr(line,3)', swap, 'declaration admittedLoans failed type checking')):
            with self.subTest(failure=failure):
                self.assertEqual(original.count(old), 1)
                script.write_text(original.replace(old, new))
                self.gate(failure)

    def test_cuts(self):
        names = (self.quote / 'units').read_text().splitlines()
        first, second, *rest = names
        for bad in (names[1:], names[:-1], [first, first, *rest], [first, 'BoundUnit01.form', *rest],
                    [first, second, first, *rest], names + [second], [first, names[-1]]):
            result = subprocess.run(['awk', '-f', self.access / 'Install.awk'],
                                    input='\n'.join(bad) + '\n', cwd=self.root, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn('invalid unit inventory', result.stderr)
            self.assertEqual(result.stdout, '')


if __name__ == '__main__':
    unittest.main()
