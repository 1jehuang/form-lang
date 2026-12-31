"""Run from repo root after building public artifacts. Never execute a candidate."""
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import re
import shutil
import struct
import sys
import subprocess
import tempfile
import unittest

CHECK = Path('scripts/kernel/machine/check.sh')
LINUX = Path('.lake/serverless/CloseProbe')
KERNEL = LINUX.with_name('form-kernel.elf')
COUNT = 'linked machine propositions'
PROOF = 'machine proof rejected:'


def symbol_address(path, symbol):
    rows = subprocess.check_output(['nm', '-n', path], text=True).splitlines()
    addr, = [int(row.split()[0], 16) for row in rows if row.endswith(' ' + symbol)]
    return addr


def locate(path, symbol):
    """Return file offset and PT_LOAD flags offset for a file-backed symbol."""
    addr = symbol_address(path, symbol)
    data = path.read_bytes()
    small = data[4] == 1
    header = 52 if small else 64
    stride, count = struct.unpack_from('<HH', data, header - 10)
    for p in range(header, header + count * stride, stride):
        if small:
            kind, off, va, _, size = struct.unpack_from('<5I', data, p)
        else:
            kind, _, off, va, _, size = struct.unpack_from('<II4Q', data, p)
        if kind == 1 and va <= addr < va + size:
            return off + addr - va, p + (24 if small else 4)
    raise AssertionError(symbol)


@lru_cache(maxsize=1)
def binder_baseline(pid, compiler, digest, arch, sources):
    # Cache only a complete successful run. The exact source snapshot
    # includes LinkProfile and every transitive proof. The PID forces
    # fresh admission after a fork. Never compile mutations here.
    modules = arch.split()[1:]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, data in sources:
            (root / name).write_bytes(data)
        out = root / 'assembly'
        out.mkdir()
        good = subprocess.run([compiler, '--assembly-set', '--architecture', arch,
                               'BindArguments.form', out], cwd=root, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if good.returncode or 'target=x86-64-system' not in good.stdout:
            raise AssertionError(good.stdout)
        if hashlib.sha256(compiler.read_bytes()).digest() != digest:
            raise AssertionError('compiler changed during admission')
        if sorted(p.name for p in out.iterdir()) != sorted(m + '.s' for m in modules):
            raise AssertionError('assembly set does not match production modules')
        assembly = {m: (out / (m + '.s')).read_bytes() for m in modules}
        if not all(assembly.values()):
            raise AssertionError('empty binder assembly')
        return frozenset(good.stdout.splitlines()), assembly


class LinkedBytes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def check_mutations(self, cases, *, unique=True):
        for src in CHECK.parent.glob('*.form'):
            shutil.copyfile(src, self.work / src.name)

        def check(root):
            return subprocess.run(['./form', '--check', self.work / (root + '.form')],
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        for root, source, old, new, theorem in cases:
            with self.subTest(root=root):
                path = self.work / (source + '.form')
                original = path.read_text()
                if unique:
                    self.assertEqual(original.count(old), 1)
                else:
                    self.assertIn(old, original)
                good = check(root)
                self.assertEqual(good.returncode, 0, good.stdout)
                try:
                    path.write_text(original.replace(old, new, 1))
                    bad = check(root)
                    self.assertNotEqual(bad.returncode, 0, bad.stdout)
                    self.assertIn(f'declaration {theorem} failed type checking', bad.stdout)
                finally:
                    path.write_text(original)

    def test_high_ram_layout(self):
        # Inert ELF32 readback. The text increase moves the RO, RW and BSS
        # origins together. Check addresses independently of the boot tape.
        data = KERNEL.read_bytes()
        self.assertEqual(data[:5], b'\x7fELF\x01')
        phoff, = struct.unpack_from('<I', data, 28)
        stride, count = struct.unpack_from('<HH', data, 42)
        loads = [struct.unpack_from('<8I', data, phoff + i * stride) for i in range(count)]
        self.assertEqual([(off, va, pa, size, span, flags)
                          for kind, off, va, pa, size, span, flags, _ in loads
                          if kind == 1 and va >= 0x100000], [
            (0x1000, 0x100000, 0x100000, 0x7efda, 0x7efda, 5),
            (0x80000, 0x17f000, 0x17f000, 0x1428, 0x1428, 4),
            (0x82000, 0x181000, 0x181000, 0x58, 0x23a030, 6),
        ])
        for symbol, expected in [('__fk_ro', 0x17f000), ('__fk_rw', 0x181000),
                                 ('__bss_start', 0x182000), ('arena', 0x1cc000),
                                 ('pgPool', 0x1d8000), ('twinState', 0x2eb000),
                                 ('twinPage', 0x2f9000),
                                 ('deviceRecord', 0x3b7000), ('_end', 0x3bb030)]:
            self.assertEqual(symbol_address(KERNEL, symbol), expected, symbol)

        entry, _ = locate(KERNEL, '_start')
        self.assertEqual(entry, 0x100c)
        raw = data[entry - 12:entry - 12 + 1743]
        for offset, expected in [(36, 0x185000), (176, 0x181000), (313, 0x1cc000),
                                 (346, 0x182000), (1081, 0x1cc000)]:
            self.assertEqual(struct.unpack_from('<I', raw, offset)[0], expected, offset)
        self.assertEqual(hashlib.sha256(raw).hexdigest(),
                         '217eec0e21473f60ad1298f4dd48db3184ca0c35658a34c763a8cd8a265ff17e')

    def test_descriptor_rw_memsz(self):
        # Compare the imported tape to p_memsz, not p_filesz or a second
        # handwritten descriptor. Keep the ELF fixed during the mutation.
        data = KERNEL.read_bytes()
        self.assertEqual(data[:6], b'\x7fELF\x01\x01')
        phoff, = struct.unpack_from('<I', data, 28)
        stride, count = struct.unpack_from('<HH', data, 42)
        loads = [struct.unpack_from('<8I', data, phoff + i * stride) for i in range(count)]
        span, = [row[5] for row in loads if row[0] == 1 and row[6] == 6]
        self.assertEqual(span, 0x23a030)
        tape = 'x4 ' + ' '.join(f'b{byte:02x}' for byte in struct.pack('<I', span))
        (self.work / 'DescriptorSpan.form').write_text(
            'import DescriptorBytes\n'
            f'theorem descriptorSpan : EntryMatch descMemSize ({tape}) := entrySame descMemSize\n')
        # Reject legacy spans (including 15 APs) and both one-page shifts.
        self.check_mutations([
            ('DescriptorSpan', 'DescriptorBytes', 'def descMemSize : XTape := ' + tape,
             'def descMemSize : XTape := x4 b30 ' + stale, 'descriptorSpan')
            for stale in ('bf0 b17 b00', 'b70 b1b b00', 'b90 b1b b00', 'b80 b1b b00',
                          'b90 b23 b00', 'bb0 b23 b00')])

    def test_relocated_visit_stack(self):
        # The 176-byte visit frame straddles the *byte* carry below
        # 0x1cc000. Restore earlier page bytes one operand at a time,
        # without changing the slot, displacement, or arithmetic laws.
        cases = []
        for index in range(22):
            low = (-8 * index) & 255
            offset = 8 * (21 - index)
            start = f'sub b{low:02x}'
            after = 'bc0' if not index else 'bbf'
            for top, below in [('b40', 'b3f'), ('b50', 'b4f'),
                               ('b60', 'b5f'), ('b70', 'b6f'), ('b80', 'b7f'),
                               ('b90', 'b8f'), ('ba0', 'b9f'), ('bb0', 'baf')]:
                before = top if not index else below
                cases.append(('RequireVisitStorage', 'VisitPosition',
                              f'{start} {after} b08 bf8', f'{start} {before} b08 bf8',
                              f'qFrame{index + 1}'))
                cases.append(('RequireVisitStorage', 'VisitPosition',
                              f'add b50 bbf b{offset:02x}', f'add b50 {below} b{offset:02x}',
                              f'qShifted{index + 1}'))
        self.check_mutations(cases)

    def test_relocated_branch_witnesses(self):
        # Previous sites still encode legal words. Neither an old PC nor
        # its old helper displacement proves the decision at the new PC.
        self.check_mutations([
            # Keep the new quiet-return origins but try the old displacements.
            ('RequireTidEngine', 'TidRelocate', 'ahead bfe b16 b10 b54 b00 b00',
             'ahead bfe b16 b10 b58 b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b5f b17 b10 b76 bee b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b77 b17 b10 b9f b03 b00',
             'ahead b77 b17 b10 b22 b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead b1d b1b b10 b60 ba8 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b3d b1b b10 b21 b00 b00',
             'ahead b3d b1b b10 b1d b00 b00', 'tRelocate'),
            # PTY relocation: the old PCs and displacements remain legal words.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6',
             'ahead bf0 b24 b10 bf8 bd5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce',
             'backTask xFalse bf5 bfa bce', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34',
             'ahead bd2 bfa b11 b2e b35', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee',
             'ahead b63 b17 b10 bbd bed', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue b35 b05 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead b79 b05 b12 b09 b00 b00', 'tRelocate'),
            # Reject the previous page, task and data witnesses independently.
            ('RequireTidEngine', 'TidRelocate', 'ahead b5e b16 b10 ba2 ba9 b0c',
             'ahead b5e b16 b10 ba2 b99 b0c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b0a b1e b10 bd4 bd2 b07',
             'ahead b0a b1e b10 bd4 bc2 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b13 bfa b11 bed b25 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead ba0 b17 b10 b60 b98 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bde bf0 b17 bba b00 b00',
             'ahead bde be0 b17 bba b00 b00', 'tRelocate'),
            ('PageSolver', 'PageTargets', 'forward bd8 b66 b6e',
             'forward b19 b66 b6e', 'jBranches'),
            ('PageSolver', 'PageTargets', 'backward b26 b66 b1a ba0',
             'backward b67 b65 bd9 ba0', 'jRootTarget'),
            ('PageLimitRun', 'PageRejects', 'forward b83 b65 b15',
             'forward bc4 b64 b15', 'jRejects'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6',
             'ahead bf0 b24 b10 b39 bd5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce',
             'backTask xFalse b36 bfa bce', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee',
             'ahead b63 b17 b10 bfe bec', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue b76 b04 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead bba b04 b12 b09 b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5e b16 b10 ba2 ba9 b0c',
             'ahead b5e b16 b10 ba2 b89 b0c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b0a b1e b10 bd4 bd2 b07',
             'ahead b0a b1e b10 bd4 bb2 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b13 bfa b11 bed b15 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead ba0 b17 b10 b60 b88 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bde bf0 b17 bba b00 b00',
             'ahead bde bd0 b17 bba b00 b00', 'tRelocate'),
            ('PageSolver', 'PageTargets', 'forward bd8 b66 b6e',
             'forward b26 b64 b6e', 'jBranches'),
            ('PageSolver', 'PageTargets', 'backward b26 b66 b1a ba0',
             'backward b08 b64 bcc ba2', 'jRootTarget'),
            ('PageLimitRun', 'PageRejects', 'forward b83 b65 b15',
             'forward bd1 b62 b15', 'jRejects'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6',
             'ahead bf0 b24 b10 bc3 bcc', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce',
             'backTask xFalse bc0 bf1 bce', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6',
             'ahead bf0 b24 b10 b0e bcf', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce',
             'backTask xFalse b0b bf4 bce', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5e b16 b10 ba2 ba9 b0c',
             'ahead b5e b16 b10 ba2 b09 b0c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b0a b1e b10 bd4 bd2 b07',
             'ahead b0a b1e b10 bd4 b32 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bcc bf2 b11 b34 b9d b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead ba0 b17 b10 b60 b08 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bde bf0 b17 bba b00 b00',
             'ahead bde b50 b17 bba b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34',
             'ahead bcc bf2 b11 b18 b9c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee',
             'ahead b63 b17 b10 bd3 be6', 'tRelocate'),
            # Earlier admitted images: moved task calls, RIP loads and edges.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 bf2 bcd b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse bef bf2 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bcc bf2 b11 b34 bbd b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 bb7 be5 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse b2f bfd b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead b73 bfd b11 b09 b00 b00', 'tRelocate'),
            # Earlier low word with the wrong 64 KiB origin page.
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse b8e b01 b8e bf5', 'tRelocate'),
            # Previous page-walk origin or helper alone is insufficient.
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b13 bfa b11 b2e b35 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bd2 bfa b11 bed b25 b0e', 'tRelocate'),
            ('PageSolver', 'PageTargets', 'backward b26 b66 b1a ba0',
             'backward b67 b65 b1a ba0', 'jRootTarget'),
            ('PageSolver', 'PageTargets', 'backward b26 b66 b1a ba0',
             'backward b26 b66 bd9 ba0', 'jRootTarget'),
            ('PageSolver', 'PageTargets', 'backward b26 b66 b1a ba0',
             'backward b08 b64 bd9 ba0', 'jRootTarget'),
            ('PageSolver', 'PageTargets', 'backward b26 b66 b1a ba0',
             'backward b67 b65 b38 ba2', 'jRootTarget'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b2b bf7 b11 bdb bbc b0d', 'tRelocate'),
            # Stale task origins, calls, and task-map load from the previous layout.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 b8b bd1 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse b88 bf6 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b65 bf6 b11 b9b bc9 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 b50 be9 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue bc8 b00 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead b0c b01 b12 b09 b00 b00', 'tRelocate'),
            # Before scratch: Task was 153 bytes earlier and data one page lower.
            ('RequireTidEngine', 'TidRelocate', 'ahead b5e b16 b10 ba2 ba9 b0c',
             'ahead b5e b16 b10 ba2 b39 b0c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b0a b1e b10 bd4 bd2 b07',
             'ahead b0a b1e b10 bd4 b62 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 bb8 bd1 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse bb5 bf6 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b92 bf6 b11 b6e bc9 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 b7d be9 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue bf5 b00 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead b39 b01 b12 b09 b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead ba0 b17 b10 b60 b38 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bde bf0 b17 bba b00 b00',
             'ahead bde b80 b17 bba b00 b00', 'tRelocate'),
            # Before multicore: task code was 67 bytes earlier, data unchanged.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 b51 bd2 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse b4e bf7 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b2b bf7 b11 bd5 bd8 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 b16 bea b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue b8e b01 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead bd2 b01 b12 b09 b00 b00', 'tRelocate'),
            # Isolate the page selector and the stale map displacement at live PCs.
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse bd1 b01 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b6e bf7 b11 bd5 bd8 b0d', 'tRelocate'),
            # Before high RAM: Task was 136 bytes earlier and data one page lower.
            ('RequireTidEngine', 'TidRelocate', 'ahead b5e b16 b10 ba2 ba9 b0c',
             'ahead b5e b16 b10 ba2 b49 b0c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b0a b1e b10 bd4 bd2 b07',
             'ahead b0a b1e b10 bd4 b72 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 b94 bd2 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse b91 bf7 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b6e bf7 b11 b92 bd8 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 b59 bea b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue bd1 b01 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead b15 b02 b12 b09 b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead ba0 b17 b10 b60 b48 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bde bf0 b17 bba b00 b00',
             'ahead bde b90 b17 bba b00 b00', 'tRelocate'),
            # Isolate the page selector and the stale map displacement at live PCs.
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse b59 b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bf6 bf7 b11 b92 bd8 b0d', 'tRelocate'),
            # Before PC scratch: Task was nine bytes earlier.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 b1c bd3 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse b19 bf8 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bf6 bf7 b11 b0a be8 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 be1 bea b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue b59 b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead b9d b02 b12 b09 b00 b00', 'tRelocate'),
            # Isolate page selection and the old map displacement at the new PCs.
            # Isolate the page selector and the stale map displacement at live PCs.
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse b62 b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bff bf7 b11 b0a be8 b0d', 'tRelocate'),
            # Before stamps: Task was 54 bytes earlier.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 b25 bd3 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse b22 bf8 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bff bf7 b11 b01 be8 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 bea bea b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue b62 b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead ba6 b02 b12 b09 b00 b00', 'tRelocate'),
            # Isolate page selection and the old map displacement at the new PCs.
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse b98 b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b35 bf8 b11 b01 be8 b0d', 'tRelocate'),
            # Reject the previous MOV, CALL and branch words at their new sites, too.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6',
             'ahead bf0 b24 b10 b5b bd3', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce',
             'backTask xFalse b58 bf8 bce', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5e b16 b10 ba2 ba9 b0c',
             'ahead b5e b16 b10 ba2 b59 b0c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b0a b1e b10 bd4 bd2 b07',
             'ahead b0a b1e b10 bd4 b82 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b35 bf8 b11 bcb be7 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead ba0 b17 b10 b60 b58 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bde bf0 b17 bba b00 b00',
             'ahead bde ba0 b17 bba b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34',
             'ahead b35 bf8 b11 bcb be7', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee',
             'ahead b63 b17 b10 b20 beb', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 b5b bd3 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse b58 bf8 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 b20 beb b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue b98 b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead bdc b02 b12 b09 b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse bed b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6',
             'ahead bf0 b24 b10 b71 bd3', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce',
             'backTask xFalse b6e bf8 bce', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5e b16 b10 ba2 ba9 b0c',
             'ahead b5e b16 b10 ba2 b79 b0c', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b0a b1e b10 bd4 bd2 b07',
             'ahead b0a b1e b10 bd4 ba2 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b4b bf8 b11 bb5 b07 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b1d b1b b10 be3 ba4 b0e',
             'ahead ba0 b17 b10 b60 b78 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bde bf0 b17 bba b00 b00',
             'ahead bde bc0 b17 bba b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34',
             'ahead b4b bf8 b11 bb5 b07', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee',
             'ahead b63 b17 b10 b36 beb', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 b71 bd3 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse b6e bf8 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 b36 beb b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue bae b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead bf2 b02 b12 b09 b00 b00', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse bae b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b4b bf8 b11 b92 bd8 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b80 bf7 b11 b80 be8 b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse be3 b01 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b80 bf7 b11 bdb bbc b0d', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6',
             'ahead bf0 b24 b10 b1c bd3', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce',
             'backTask xFalse b19 bf8 bce', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34',
             'ahead bf6 bf7 b11 b0a be8', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee',
             'ahead b63 b17 b10 be1 bea', 'tRelocate'),
            # Before 96 CPUs: Task was 393 bytes earlier, taskMap stayed fixed.
            ('RequireTidEngine', 'TidRelocate', 'ahead bf0 b24 b10 bb1 bd6 b01',
             'ahead bf0 b24 b10 bb0 bd3 b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xFalse bae bfb bce bff',
             'backTask xFalse bad bf8 bce bff', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead b8a bf8 b11 b76 b17 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b5f b17 b10 b7a bee b01',
             'ahead b63 b17 b10 b75 beb b01', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xTrue bed b02 b8e bf5', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'ahead b32 b06 b12 b09 b00 b00',
             'ahead b31 b03 b12 b09 b00 b00', 'tRelocate'),
            # Isolate stale taskMap displacement and wrong taskComplete page at live PCs.
            ('RequireTidEngine', 'TidRelocate', 'ahead b8b bfb b11 b75 b34 b0e',
             'ahead bd2 bfa b11 b76 b17 b0e', 'tRelocate'),
            ('RequireTidEngine', 'TidRelocate', 'backTask xTrue bee b05 b8e bf5',
             'backTask xFalse b35 b05 b8e bf5', 'tRelocate'),
        ])

    def test_typed_jump_completions(self):
        # Swap two V arguments only in the callback used by this cut.
        trace = (CHECK.parent / 'BindFlatTrace.form').read_text()
        for branch, module, call in [
            ('Move_variable', 'Reindex', 'tail pool p q j'),
            ('Move_changed', 'Reindex', 'tail pool p q j'),
            ('Move_right', 'Reindex', 'opMove p q j l g'),
            ('Match_binder', 'Equality', 'opCompareFun p q j l'),
            ('Judge_witness', 'Replay', 'opInfer p q j'),
        ]:
            with self.subTest(branch=branch):
                plan = f'(Plan_bv{branch} V M)'
                self.assertEqual(trace.count(plan), 1)
                start = trace.index(plan)
                end = trace.index(call, start) + len(call)
                cut = trace[start:end]
                self.assertNotIn('(Plan_bv', cut[len(plan):])
                self.assertNotIn('\n\n', cut)
                self.assertEqual(cut.count(call), 1)
                wrong = cut.replace(call, call.replace('p q', 'q p'))
                theorem = 'vrDo' + branch.split('_')[0]
                self.check_mutations([('BindRam' + module, 'BindFlatTrace', cut, wrong, theorem)])

    def test_split_ledger(self):
        # The ledger can span two checked modules. Neither the second copy
        # nor its receipt can substitute for retaining the entire prefix.
        self.check_mutations([
            ('BindRateParts', 'BindRateParts', 'save first p n (fun (ok : V)',
             'save first p size (fun (ok : V)', 'lvBoth'),
            ('BindRateParts', 'BindRateParts', 'eq ok (lit 0x0) bad',
             'eq ok (lit 0x1) bad', 'lvBoth'),
            ('BindRateParts', 'BindRateParts', 'copy start v (sat size n)',
             'copy start p (sat size n)', 'lvBoth'),
            ('BindRateParts', 'BindRateParts', 'save name tail (sat finish tail) ret',
             'save name tail (sat finish n) ret', 'lvBoth'),
        ])

    def test_binder_controls(self):
        # A type-correct plan is not necessarily safe. Even on its own it
        # must support the published control-flow law for the same operands.
        self.check_mutations([
            ('BindMainLaw', 'BindCommandBlockFlow', 'eq v_ok42 (lit bvZero)', 'eq v_ok40 (lit bvZero)', 'bcPublish'),
            ('BindMainLaw', 'BindCommandBlockFlow', 'eq v_n33 v_ok34', 'eq v_n33 v_n33', 'bcPublish'),
            ('BindMainLaw', 'BindCommandBlockFlow', 'v_ok66 : V) =>\n    ret (lit bvOne)',
             'v_ok66 : V) =>\n    ret (lit bvZero)', 'bcPublish'),
            ('BindLowerLaw', 'BindLowerFlow', 'write64 in_argv (lit 0x8) in_file',
             'write64 in_argv (lit 0x8) in_src', 'bcBegin'),
            ('BindLowerLaw', 'BindLowerFlow', 'eq v_ok21 (lit 0x1)', 'eq (lit 0x1) (lit 0x1)', 'bcLower'),
            ('BindInputLaw', 'BindInputFlow', 'lt (lit 0x82) in_argc',
             'lt (lit 0x83) in_argc', 'bcInput'),
            ('BindInputLaw', 'BindInputFlow', 'use_bindImage at_lvImage v_size4',
             'use_bindImage at_lvRates v_size4', 'bcInput'),
            ('BindReadLaw', 'BindInputFlow', 'use_bstSame v_path8 in_base v_n9',
             'use_bstSame v_path8 in_base in_remain', 'bcRead'),
            ('BindReadLaw', 'BindInputFlow', 'use_lvSource in_dir in_path in_base in_n',
             'use_lvSource in_dir in_path in_base in_left', 'bcAdvance'),
            ('BindUnitLaw', 'BindRetainFlow', 'eq v_m7 in_n', 'eq in_n in_n', 'bcUnit'),
            ('BindStableLaw', 'BindRetainFlow', 'eq v_m10 v_size8', 'eq v_size8 v_size8', 'bcStable'),
            ('BindStableLaw', 'BindRetainFlow', 'to_again at_bstItems v_n1',
             'to_again at_bstCount v_n1', 'bcRecheck'),
            ('BindProgramLaw', 'BindProgramFlow', 'eq v_ok17 (lit 0x0)', 'eq v_ok15 (lit 0x0)', 'bcProgram'),
            ('BindPortalLaw', 'BindPortalFlow', 'at_bprRoot22 at_bprHead22 (fun',
             'at_bprRoot21 at_bprHead22 (fun', 'bcProviders'),
            ('BindPortalLaw', 'BindPortalFlow', 'use_bprClose (lit 0x16)',
             'use_bprClose (lit 0x8)', 'bcProviders'),
            ('BindGrantLaw', 'BindStaticFlow', 'use_bnsSubmit at_bnsPhysical',
             'use_bnsSubmit at_bnsPay21', 'bcApplied'),
            ('BindGrantLaw', 'BindStaticFlow', 'use_bnsSubmit at_bnsLiveEnd',
             'use_bnsSubmit at_bnsLiveOffers', 'bcStatic'),
            ('BindBundleLaw', 'BindGroupsFlow', 'eq in_group in_groups', 'eq in_group in_group', 'bcBundle'),
            ('BindBundleLaw', 'BindGroupsFlow', 'eq v_result45 (lit 0x0)',
             'eq v_result43 (lit 0x0)', 'bcBundle'),
            ('BindReceiptLaw', 'BindSlotFlow', 'eq in_ok (lit bvZero)', 'eq v_size4 (lit bvZero)', 'bcReceipt'),
            ('BindWaitLaw', 'BindSlotFlow', 'eq v_ok14 (lit bvZero)', 'eq v_ok14 v_ok14', 'bcWait'),
            ('BindBatch', 'BindLogFlow', 'eq hits (lit 0x80)', 'eq hits (lit 0x29)', 'bcBatch'),
            ('BindBatch', 'BindLogFlow', 'eq hits (lit 0x1)', 'eq hits (lit 0x2)', 'bcBatch'),
            ('BindBatch', 'BindLogFlow', 'eq in_wanted at_bjInfer\n', 'eq in_wanted in_wanted\n', 'bcBatch'),
        ])

    def test_frame_controls(self):
        # The flow obligations are about operands and guards, not merely
        # the presence of a call somewhere in an accepting function.
        self.check_mutations([
            ('BindMainLaw', 'BindCommandBlockFlow', 'eq v_ok44 (lit bvZero)', 'eq v_ok42 (lit bvZero)', 'bcPublish'),
            ('BindReceiptLaw', 'BindSlotFlow', 'eq v_ok15 (lit bvZero)', 'eq in_ok (lit bvZero)', 'bcReceipt'),
            ('BindFrameLaw', 'BindFramesFlow', 'eq v_ok15 (lit bvZero)', 'eq v_ok13 (lit bvZero)', 'bkFrameLaw'),
            ('BindFrameLaw', 'BindFramesFlow', 'use_bkAccept v_role0 at_bkTable',
             'use_bkAccept v_role0 at_bkBytes', 'bkFrameLaw'),
            ('BindReportLaw', 'BindRoleFlow', 'eq v_c30 v_d31', 'eq v_c30 v_c30', 'bkReportLaw'),
            ('BindLabelLaw', 'BindLookupFlow', 'eq v_same24 (lit bvZero)',
             'eq v_same24 v_same24', 'bkLabelLaw'),
            ('BindKeepLaw', 'BindRootsFlow', 'eq v_old3 v_ref0', 'eq v_old3 v_old3', 'bkKeepLaw'),
            ('BindNodesLaw', 'BindNodesFlow', 'eq v_x17 in_tag', 'eq v_x17 v_x17', 'bkNodeLaw'),
            ('BindTapeLaw', 'BindTapeFlow', 'lt in_depth in_arg', 'lt in_arg in_depth', 'bkTapeScope'),
            ('BindTapeLaw', 'BindTapeFlow', 'eq in_done in_n', 'eq in_done in_done', 'bkTapeEnd'),
            ('BindExportLaw', 'BindExportsFlow', 'eq v_test4 (lit bvZero)\n              (lt',
             'eq v_test4 v_test4\n              (lt', 'bkExportLaw'),
            ('BindArgumentLaw', 'BindArgumentsFlow', 'eq v_ok9 (lit 0x0)',
             'eq v_ok7 (lit 0x0)', 'bkArgumentLaw'),
            ('BindLeafLaw', 'BindDomainFlow', 'eq in_x in_y', 'eq in_x in_x', 'bkLeafLaw'),
            ('BindWalkLaw', 'BindDomainFlow', 'plus in_depth (lit 0x1)',
             'plus in_depth (lit 0x0)', 'bkVisitOnce'),
            ('BindWalkLaw', 'BindDomainFlow', 'read64 v_top35 (lit 0x10)',
             'read64 v_top35 (lit 0x8)', 'bkVisitOnce'),
            ('BindWalkLaw', 'BindDomainFlow', 'write64 in_top (lit 0x8) v_y17',
             'write64 in_top (lit 0x8) v_x16', 'bkVisitOnce'),
            ('BindApplyLaw', 'BindDomainFlow', 'plus in_p (lit 0x8)',
             'plus in_p (lit 0x10)', 'bkApplyOne'),
            ('BindSpineLaw', 'BindSpineFlow', 'eq v_check22 in_result',
             'eq v_check22 v_check22', 'bkSpineLaw'),
            ('BindIndexLaw', 'BindIndexesFlow', 'eq v_right8 (lit 0x0)',
             'eq v_right8 v_right8', 'bkIndexLaw'),
            ('BindVerifyLaw', 'BindVerifyFlow', 'use_bkvUse at_bkgFinal (lit 0x16)',
             'use_bkvUse at_bkgFinal (lit 0x8)', 'bkVerifyLaw'),
            ('BindUseLaw', 'BindVerifyFlow', 'eq v_expected11 (lit 0x0)',
             'eq (lit 0x0) (lit 0x0)', 'bkUseLaw'),
            ('BindLaunchLaw', 'BindVerifyFlow', 'mul in_groups (lit 0x2)',
             'mul in_groups (lit 0x1)', 'bkLaunchLaw'),
        ])

    @staticmethod
    def proof_order(root):
        # The v2 pin discovers imports one frontier at a time. Rescan
        # resolved parents in import order, including diamond imports
        # once only. Only the disposable tests may recalculate this pin.
        order = [root]
        while True:
            known, seen = set(order), set()

            def visit(stem):
                if stem in seen:
                    return
                seen.add(stem)
                if stem not in known:
                    order.append(stem)
                    return
                text = (CHECK.parent / (stem + '.form')).read_text()
                for name in re.findall(r'^import (\w+)$', text, re.M):
                    visit(name)

            visit(root)
            if len(order) == len(known):
                return order

    def admitted_binder(self, order, receipts):
        # Change just the implementation, then the implementation AND
        # plan. Acknowledge each new hash in this disposable fixture only:
        # rejection must come from the actual proof, not a stale hash.
        target = order[0]
        sources = tuple((p.name, p.read_bytes()) for p in sorted(CHECK.parent.glob('*.form')))
        snapshot = dict(sources)
        for stem in (*order, 'LinkProfile'):
            file = stem + '.form'
            (self.work / file).write_bytes(snapshot[file])
        arch, = re.findall(r"^    architecture='(2:[^']+)'$", CHECK.read_text(), re.M)
        profile = self.work / 'LinkProfile.form'
        template = profile.read_text()
        self.assertEqual(arch.split()[1:], re.findall(r'^module (\w+) ', template, re.M))
        compiler = Path('form').resolve()
        digest = hashlib.sha256(compiler.read_bytes()).digest()
        # Several independent modules can be challenged in the same test.
        out = self.work / (target + '.checked.s')

        def revised_profile():
            # The import order is deliberate. Check the positive control
            # against the actual production pin before exercising changes.
            h = hashlib.sha256()
            for stem in order:
                h.update(stem.encode() + b'\0' + (self.work / (stem + '.form')).read_bytes() + b'\0')
            revised, count = re.subn(r'^module ' + target + r' [0-9a-f]{64}$',
                                     'module ' + target + ' ' + h.hexdigest(),
                                     template, flags=re.M)
            self.assertEqual(count, 1)
            return revised

        self.assertEqual(template, revised_profile())
        approved, = re.findall(r'^contract ([0-9a-f]{64})$', template, re.M)
        self.assertTrue(template.endswith('contract ' + approved + '\n'))
        self.assertEqual(arch.split()[0], '2:' + hashlib.sha256(profile.read_bytes()).hexdigest() + ':' + approved)
        checked, assembly = binder_baseline(os.getpid(), compiler, digest, arch, sources)
        for receipt in receipts:
            self.assertTrue(f'checked {receipt} by term' in checked, receipt)
        saved = assembly[target]
        out.write_bytes(saved)

        def compile_binder():
            profile.write_text(revised_profile())
            key = '2:' + hashlib.sha256(profile.read_bytes()).hexdigest() + ':' + approved
            self.assertEqual(hashlib.sha256(compiler.read_bytes()).digest(), digest)
            return subprocess.run([compiler, '--assembly', '--architecture',
                                   key + ' ' + arch.split(' ', 1)[1], target + '.form', out],
                                  cwd=self.work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        def challenge(theorem, *changes):
            # Re-pin every altered file, including any locally adjusted
            # proof. The enclosing law must still reject this revision.
            originals = {}
            try:
                for stem, old, new in changes:
                    file = self.work / (stem + '.form')
                    before = file.read_text()
                    if stem.endswith('Law'):
                        # Change the statement and its proof together.
                        self.assertIn(old, before)
                    else:
                        self.assertEqual(before.count(old), 1)
                    originals.setdefault(file, before)
                    file.write_text(before.replace(old, new))
                run = compile_binder()
                self.assertNotEqual(run.returncode, 0, run.stdout)
                self.assertIn(f'declaration {theorem} failed type checking', run.stdout)
                self.assertEqual(out.read_bytes(), saved)
            finally:
                profile.write_text(template)
                for file, original in originals.items():
                    file.write_text(original)

        return challenge

    def test_retained_payloads(self):
        trial = self.admitted_binder(self.proof_order("BindRetain"), [
            "ArchFlow_bstBorrow", "ArchFlow_bstFind_again", "ArchFlow_bstKeep",
            "ArchFlow_bstStable", "ArchFlow_bstStable_again", "ArchLaw_bcBorrow",
            "ArchLaw_bcSeek", "ArchLaw_bcLoan"])
        for flow, old, new in [
            ("bstBorrow", "if size != n goto miss", "if size != size goto miss"),
            ("bstBorrow", "bsBytes data saved n", "bsBytes data data n"),
            ("bstBorrow", "if ok != 1 goto miss", "if ok == 1 goto miss"),
            ("bstFind_again", "if i == 0 goto miss", "if i == 1 goto miss"),
            ("bstFind_again", "p = p + 24\ni = i - 1", "p = p + 16\ni = i - 1"),
            ("bstKeep", "if i >= 4096 goto bad", "if i > 4096 goto bad"),
            ("bstKeep", "call bstFind data n i", "call bstFind data n n"),
            ("bstKeep", "left = i * 24", "left = i * 16"),
            ("bstKeep", "store64 p m", "store64 p data"),
            ("bstKeep", "next = j + t", "next = j + 1"),
            ("bstKeep", "if old != 0 goto room", "if old == 0 goto room"),
            ("bstKeep", "next = next + n", "next = next + 1"),
            ("bstKeep", "if next > 134217728 goto bad", "if next > 100663296 goto bad"),
            ("bstKeep", "store64 used next", "store64 used j"),
            ("bstKeep", "store64 p old 8", "store64 p data 8"),
            ("bstKeep", "store64 p old 8", "store64 p old 16"),
            ("bstKeep", "store64 p n 16", "store64 p n 8"),
            ("bstKeep", "store64 count i", "store64 count j"),
            ("bstStable", "n = load64 p\nif n == 0 goto empty", "n = load64 p 8\nif n == 0 goto empty"),
            ("bstStable_again", "name = load64 p", "name = load64 p 8"),
            ("bstStable_again", "name = load64 p\nsaved = load64 p 8", "name = load64 p\nsaved = load64 p 16"),
            ("bstStable_again", "size = load64 p 16\nm = size + 1", "size = load64 p 8\nm = size + 1"),
            ("bstStable_again", "bindRead name tmp m", "bindRead saved tmp m"),
            ("bstStable_again", "if m != size goto bad", "if m < size goto bad"),
            ("bstStable_again", "bsBytes tmp saved size", "bsBytes tmp tmp size"),
            ("bstStable_again", "p = p + 24\nn = n - 1", "p = p + 48\nn = n - 1"),
            ("bstStable_again", "if n != 0 goto again", "if n == 0 goto again"),
        ]:
            with self.subTest(flow=flow, mutation=new):
                trial("ArchFlow_" + flow, ("BindRetain", old, new))

        # Even a matching plan cannot authorize a self-comparison or empty span.
        for args, plan in [("data data n", "data data n"), ("data saved 0", "data saved (lit 0x0)")]:
            with self.subTest(args=args):
                trial("bcBorrow",
                      ("BindRetain", "bsBytes data saved n", "bsBytes " + args),
                      ("BindRetainFlow", "bytes data saved n", "bytes " + plan))

        # Each name still consumes its own bytes and record. Neither a
        # matching text edit nor a valid profile pin may authorize a
        # different stride, pointer or allocation high water mark.
        for law, old, new, plan, drift in [
            ("bcSeek", "p = p + 24\ni = i - 1", "p = p + 16\ni = i - 1",
             "plus p (lit 0x18)", "plus p (lit 0x10)"),
            ("bcSeek", "return hit", "return data", "(ret hit)", "(ret data)"),
            ("bcLoan", "if next > 134217728 goto bad", "if next > 134217729 goto bad",
             "lt (lit 0x8000000) limit fail", "lt (lit 0x8000001) limit fail"),
            ("bcLoan", "next = next + n", "next = next + 1",
             "plus after n", "plus after (lit 0x1)"),
            ("bcLoan", "store64 p old 8", "store64 p data 8",
             "slot (lit 0x8) source", "slot (lit 0x8) data"),
            ("bcLoan", "next = j + t", "next = j + 1",
             "plus j t", "plus j (lit 0x1)"),
        ]:
            with self.subTest(law=law, mutation=new):
                trial(law, ("BindRetain", old, new), ("BindRetainFlow", plan, drift))

    def test_ledger_windows(self):
        challenge = self.admitted_binder(self.proof_order('BindGroups'), [
            'ArchFlow_bqLedger', 'ArchFlow_bqLedger_next', 'ArchFlow_bqLedger_node',
            'ArchLaw_bqSilent'])
        for old, new in [
            ('if row >= stop goto bad', 'if row > stop goto bad'),
            ('if span > 81920 goto bad', 'if span > 81960 goto bad'),
            ('span = span % 40', 'span = span % 20'),
        ]:
            challenge('ArchFlow_bqLedger', ('BindGroups', old, new))
        for old, new in [
            ('if n >= 2048 goto bad', 'if n >= 2049 goto bad'),
            ('if span < 40 goto bad', 'if span < 39 goto bad'),
            ('if p < base goto bad', 'if p > base goto bad'),
        ]:
            challenge('ArchFlow_bqLedger_next', ('BindGroups', old, new))

        edge = ('BindGroups', 'edge = base + 65490', 'edge = base + 65491')
        challenge('ArchFlow_bqLedger_next', edge)
        # Move only the plan comparison, leaving the quiet law's bound intact.
        challenge('bqSilent', edge, ('BindGroupsFlow',
                  'lt (plus at_bqList (lit 0xffd2)) in_p',
                  'lt (plus at_bqList (lit 0xffd3)) in_p'))

    def test_domain_implementation(self):
        order = self.proof_order('BindDomain')
        challenge = self.admitted_binder(order, [
            'ArchFlow_bkApply_loop', 'ArchLaw_bkLeafLaw', 'ArchLaw_bkApplyLaw',
            'ArchLaw_bkWalkLaw', 'ArchLaw_bkSubstLaw', 'ArchLaw_bkTelescopeLaw',
            'ArchLaw_brMemory', 'ArchLaw_brSelector'])

        # Check against the proof's body instead of its declared type.
        body = ('BindDomain', 'actual = load64 commit 8', 'actual = load64 commit 16')
        read = ('BindDomainFlow', 'read64 v_commit12 (lit 0x8)', 'read64 v_commit12 (lit 0x10)')
        challenge('ArchFlow_bkApply_loop', body)
        challenge('bkApplyOne', body, read)
        challenge('bkChainStep', body, read,
                  ('BindApplyLaw', 'decl (lit 0x8)', 'decl (lit 0x10)'))

        # Keep the local walk or leaf proof consistent with the bug.
        # Neither a missing binder nor the wrong outer argument meets
        # the structural substitution statement on the entry snapshot.
        challenge('bkSubstLaw',
                  ('BindDomain', 'other = depth + 1', 'other = depth + 0'),
                  ('BindDomainFlow', 'plus in_depth (lit 0x1)', 'plus in_depth (lit 0x0)'),
                  ('BindWalkLaw', 'plus d (lit 0x1)', 'plus d (lit 0x0)'),
                  ('BindWalkLaw', 'let deeper := plus d one;', 'let deeper := plus d z;'))
        challenge('bkSubstLaw',
                  ('BindDomain', 'slot = count - i', 'slot = count - depth'),
                  ('BindDomainFlow', 'sat in_count v_i5', 'sat in_count in_depth'),
                  ('BindLeafLaw', 'sat count (sat i depth)', 'sat count depth'))

    def test_export_implementation(self):
        order = self.proof_order('BindExports')
        challenge = self.admitted_binder(order, [
            'ArchFlow_bkCommit', 'ArchFlow_bkThm', 'ArchFlow_bkDef',
            'ArchLaw_bkTheoremLaw', 'ArchLaw_bkDefinitionLaw'])
        challenge('bzStampCommit',
                  ('BindExports', 'if tag != kind goto bad', 'if tag != tag goto bad'),
                  ('BindPostedFlow', 'eq v_tag4 in_kind', 'eq v_tag4 v_tag4'))
        challenge('bkTheoremLaw',
                  ('BindExports', 'ty = load64 decl 8', 'ty = load64 decl 16'),
                  ('BindPostedFlow', 'read64 v_decl0 (lit bvEight) (fun (v_ty2',
                   'read64 v_decl0 (lit bvSixteen) (fun (v_ty2'))
        challenge('bkDefinitionLaw',
                  ('BindExports', 'body = load64 decl 16', 'body = load64 decl 8'),
                  ('BindPostedFlow', 'read64 v_decl0 (lit bvSixteen) (fun (v_body2',
                   'read64 v_decl0 (lit bvEight) (fun (v_body2'))

    def test_consumer_implementation(self):
        order = self.proof_order('BindSpine')
        challenge = self.admitted_binder(order, [
            'ArchFlow_bksBinders_loop', 'ArchFlow_bksHead_loop', 'ArchFlow_bkSpine',
            'ArchLaw_bkSpineLaw', 'ArchLaw_bkSpineEntryLaw', 'ArchLaw_bkPairsLaw',
            'ArchLaw_bkHeadLaw', 'ArchLaw_bkConsumerLaw'])
        challenge('bkPairsLaw',
                  ('BindSpine', 'if domain != other goto bad', 'if domain != domain goto bad'),
                  ('BindSpineFlow', 'eq v_domain11 v_other13', 'eq v_domain11 v_domain11'))
        challenge('bkHeadLaw',
                  ('BindSpine', 'if index != i goto bad', 'if index != n goto bad'),
                  ('BindSpineFlow', 'eq v_index9 in_i', 'eq v_index9 in_n'))
        # The entry guard and its local law can agree on a wrong arity.
        # The outer statement still requires the actual 8 or 22 grants.
        challenge('bkConsumerLaw',
                  ('BindSpine', 'if n != 22 goto bad', 'if n != 21 goto bad'),
                  ('BindSpineFlow', 'eq in_n (lit 0x16)', 'eq in_n (lit 0x15)'),
                  ('BindSpineLaw', 'lit 0x16', 'lit 0x15'))

    def test_compact_word(self):
        trial = self.admitted_binder(self.proof_order('BindText'), [
            'ArchFlow_bindWord', 'ArchLaw_qcExpand', 'ArchLaw_qcFit'])
        larger = ('BindText', 'value < 16777216', 'value < 33554432')
        trial('ArchFlow_bindWord', larger)
        trial('qcFit', larger, ('BindTextFlow', 'lit 0x1000000', 'lit 0x2000000'))
        trial('qcFit', ('BindText', 'bgBytes out value 3', 'bgBytes out value 2'),
              ('BindTextFlow', 'bgBytes dst value (lit 0x3)', 'bgBytes dst value (lit 0x2)'))
        trial('qcExpand', ('Octets', 'XTape := x8 a b c b00 b00 b00 b00 b00',
                           'XTape := x8 a b c b01 b00 b00 b00 b00'))

    def test_read_only_extent(self):
        challenge = self.admitted_binder(self.proof_order('BindLoaded'), ['plBounds'])
        # The upper bound covers all of PT_LOAD, not only named constants.
        for old, new in ((5160, 5161), (5160, 5120), (5160, 5024), (5160, 4912), (5160, 2048), (51, 50)):
            with self.subTest(n=new):
                branch = '>' if old == 5160 else '<='
                window = 'lt (lit 0x33) n (lt (lit 0x1428) n bad next) bad'
                challenge('plBounds',
                          ('BindLoaded', f'if nr {branch} {old}', f'if nr {branch} {new}'),
                          ('BindLoadedFlow', window, window.replace(hex(old), hex(new))))

    def test_machine_evidence_inputs(self):
        # All three publishers must expect the same reviewed machine tree.
        # Check the nested linkers before paying for a full supervisor build.
        proof = hashlib.sha256()
        for pattern in ('*.form', '*.awk', 'check.sh'):
            for src in sorted(CHECK.parent.glob(pattern)):
                digest = hashlib.sha256(src.read_bytes()).hexdigest()
                proof.update(f'{digest}  {src.name}\n'.encode())
        for script, var in (('build.sh', 'evidence'), ('fip/link.sh', 'evidence'),
                            ('tenant/build.sh', 'proof')):
            with self.subTest(script=script):
                line = re.escape('${' + var + '%% *} == ') + r'([0-9a-f]{64})'
                self.assertEqual(re.findall(line, (CHECK.parent.parent / script).read_text()),
                                 [proof.hexdigest()])

    def test_constant_halves(self):
        # The two literals must cover adjacent spans. Only the suffix child
        # of the explicit cut can use them, not the prefix or grandchildren.
        trial = self.admitted_binder(self.proof_order('BindLoaded'), [
            'ArchFlow_lxRow', 'ArchFlow_lxChain', 'ArchLaw_plAligned'])
        for proc, old, new in (
                ('lxRow', 'call bgTape p q l', 'call bgTape p q r'),
                ('lxRow', 'call bgTape p u r', 'call bgTape p q r'),
                ('lxRow', 'if n > 131 goto wide', 'if n > 132 goto wide'),
                ('lxChain', 'if first == 1 goto halves', 'if first == 0 goto halves'),
                ('lxChain', 'call lxChain p m q r flag', 'call lxChain p m q r 0')):
            with self.subTest(change=new):
                trial('ArchFlow_' + proc, ('BindLoaded', old, new))

    def test_constants_split(self):
        challenge = self.admitted_binder(self.proof_order('BindLoaded'), ['plAligned'])
        for before, after, plan, mutant in (
                ('call lxChain p a t n 51', 'call lxChain p a t n 52',
                 '(prove mark)', '(prove (lit 0x34))'),
                ('call lxChain p a t n 0', 'call lxChain p a t n 51',
                 '(prove (lit 0x0))', '(prove mark)'),
                ('tag = a + 51', 'tag = a + 50', '(plus a mark)', '(plus a (lit 0x32))'),
                ('call lxDefs p tag q m', 'call lxDefs p tag t m', '(plus t mark)', 't'),
                ('call lxDefs p tag q m', 'call lxDefs p tag q n', '(sat n mark)', 'n')):
            with self.subTest(change=after):
                challenge('plAligned', ('BindLoaded', before, after),
                          ('BindLoadedFlow', plan, mutant))

    def test_input_path_capacity(self):
        trial = self.admitted_binder(self.proof_order('BindInput'), [
            'ArchFlow_bindInput', 'ArchLaw_bcInput'])
        extra = ('BindInput', 'if argc > 130 goto fail', 'if argc > 131 goto fail')
        trial('ArchFlow_bindInput', extra)
        trial('bcInput', extra,
              ('BindInputFlow', 'lt (lit 0x82) in_argc', 'lt (lit 0x83) in_argc'))
        trial('bcInput', ('BindInput', 'argc = argc - 2', 'argc = argc - 1'),
              ('BindInputFlow', 'sat in_argc (lit 0x2)', 'sat in_argc (lit 0x1)'))

    def test_portal_tail(self):
        challenge = self.admitted_binder(self.proof_order('BindGlobals'), [
            'ArchFlow_bdDecl_loop', 'ArchLaw_dgSlotRoute'])
        for before, after, plan, changed in [
            # The entire 95-lane bank precedes the device. Reject the old
            # one- and 15-lane tails, page shifts and single-byte errors.
            *((f'x = va + {size}', f'x = va + {wrong}',
               f'plus v_va23 (lit {size:#x})', f'plus v_va23 (lit {wrong:#x})')
              for size, alternatives in [(794672, (32816, 262192, 798768, 794671, 794673)),
                                         (16432, (20528, 16431, 16433))]
              for wrong in alternatives),
            *((f'if size != {size}', f'if size != {wrong}',
               f'eq width (lit {size:#x})', f'eq width (lit {wrong:#x})')
              for size, alternatives in [(778240, (16384, 245760, 782336, 778239, 778241)),
                                         (16432, (20528, 16431, 16433))]
              for wrong in alternatives),
            ('limit = load64 ctx 80\ns = addr bsTwin', 'limit = load64 ctx 72\ns = addr bsTwin',
             'read64 in_ctx (lit 0x50) (fun (limit : V) =>\n                              use_bdPrefix',
             'read64 in_ctx (lit 0x48) (fun (limit : V) =>\n                              use_bdPrefix'),
        ]:
            with self.subTest(guard=before, mutation=after):
                fault = ('BindGlobals', before, after)
                challenge('ArchFlow_bdDecl_loop', fault)
                challenge('dgSlotRoute', fault, ('BindGlobalsFlow', plan, changed))

    def test_portal_tail_native(self):
        # Use a single complete peer replay, not seven --assembly invocations
        # which each recheck all 96 modules. Extract just the real resolver,
        # diagnostics and declaration routines from that checked assembly set.
        arch, = re.findall(r"^    architecture='(2:[^']+)'$", CHECK.read_text(), re.M)
        compiler = Path('form').resolve()
        sources = tuple((p.name, p.read_bytes()) for p in sorted(CHECK.parent.glob('*.form')))
        _, checked = binder_baseline(os.getpid(), compiler, hashlib.sha256(compiler.read_bytes()).digest(),
                                     arch, sources)
        files = []
        for module, names in [('BindGlobals', ()), ('BindImage', ('biEqual', 'bindSymbol')),
                              ('BindText', ('bindText',)), ('BindGoal', ('bgText',)),
                              ('BindRates', ('brLF',)), ('BindFiles', ('bindWrite',)),
                              ('BindHost', ('fk_4_bindIO',))]:
            out = self.work / (module + '.s')
            if not names:
                out.write_bytes(checked[module])
            else:
                body = checked[module].decode()
                selected = []
                for name in names:
                    start = body.index('.globl ' + name + '\n')
                    selected.append(body[start:].split('\n.text\n', 1)[0])
                out.write_text('.text\n' + '\n'.join(selected) + '\n')
            files.append(out)
        source = self.work / 'tail.c'
        source.write_text(r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern uintptr_t bdDecl(uint64_t *, uint64_t *, char *, char *, unsigned long);
static int admit(char *name, unsigned va, unsigned size) {
    char text[160];
    int n = snprintf(text, sizeof text, ".globl %s\n%s:\n.zero %u\n.text\n", name, name, size);
    uint32_t sym[4] = {0, va};
    uint64_t ctx[25] = {[10] = 0x1c2030, [19] = (uintptr_t)sym, [20] = (uintptr_t)(sym+4),
                        [21] = (uintptr_t)name, [22] = strlen(name)+1, [24] = 1};
    uint64_t state[4] = {0, va, 1, 0};
    uintptr_t result = bdDecl(ctx, state, text, text+n, 1);
    if (result && (result != (uintptr_t)(text+n) || state[1] != va+size)) return -1;
    return result != 0;
}
int main(void) {
    if (admit("twinPage", 0x100000, 778240) != 1) return 1;
    if (admit("deviceRecord", 0x1be000, 16432) != 1) return 2;
    if (admit("twinPage", 0xff000, 778240)) return 3;
    if (admit("deviceRecord", 0x1bd000, 16432)) return 4;
    if (admit("twinPage", 0x100000, 778239)) return 5;
    if (admit("deviceRecord", 0x1be000, 16431)) return 6;
    if (admit("twinPage", 0x100000, 778241)) return 7;
    if (admit("twinPageX", 0xff000, 1) != 1) return 8;
    if (admit("deviceRec", 0xff000, 1) != 1) return 9;
    if (admit("twinPage", 0x100000, 16384)) return 10;
    if (admit("twinPage", 0x1ba000, 16384)) return 11; /* legacy placement: end - 0x8030 */
    if (admit("twinPage", 0x100000, 782336)) return 12;
    if (admit("deviceRecord", 0x1be000, 16433)) return 13;
    if (admit("deviceRecord", 0x1be000, 20528)) return 14;
    if (admit("twinPage", 0x101000, 778240)) return 15;
    if (admit("deviceRecord", 0x104000, 16432)) return 16;
    if (admit("twinPage", 0x100000, 245760)) return 17;
    if (admit("twinPage", 0x182000, 245760)) return 18; /* previous bank: end - 0x40030 */
    if (admit("deviceRecord", 0x13c000, 16432)) return 19;
    return 0;
}
''')
        exe = self.work / 'tail'
        subprocess.run(['cc', '-no-pie', '-Wl,-z,noexecstack', source, *files, '-o', exe], check=True)
        subprocess.run([exe], check=True, timeout=5)

    def test_bss_slot_capacity(self):
        challenge = self.admitted_binder(self.proof_order('BindGlobals'), [
            'ArchFlow_bdSlots', 'ArchFlow_bdDecl_loop', 'ArchLaw_dgWidths', 'ArchLaw_dgSlotRoute'])
        short = ('BindGlobals', 'if size < 393216 goto bad', 'if size < 393215 goto bad')
        challenge('ArchFlow_bdSlots', short)
        challenge('dgWidths', short,
                  ('BindGlobalsFlow', 'lt size (lit 0x60000)', 'lt size (lit 0x5ffff)'))
        challenge('dgWidths', ('BindGlobals', 'limit = name + n', 'limit = name + size'),
                  ('BindGlobalsFlow', 'let limit := plus name n', 'let limit := plus name size'))
        wrong = ('BindGlobals', 'x = x - va', 'x = x - n')
        challenge('ArchFlow_bdDecl_loop', wrong)
        challenge('dgSlotRoute', wrong,
                  ('BindGlobalsFlow', 'sat cursor v_va23', 'sat cursor v_n22'))
        challenge('dgSlotRoute',
                  ('BindGlobals', 'bdSlots name n x\nif x == 0 goto bad',
                   'bdSlots name n x\nif p == 0 goto bad'),
                  ('BindGlobalsFlow', 'eq allowed (lit 0x0)', 'eq v_p33 (lit 0x0)'))

    def test_delivery_guards(self):
        emit = self.admitted_binder(self.proof_order('BindProgram'), [
            'ArchFlow_bindProgram', 'ArchFlow_bpgTrees'])
        emit('ArchFlow_bindProgram', ('BindProgram', 'parts > 320', 'parts > 321'))
        emit('ArchFlow_bpgTrees', ('BindProgram', 'limit = parts + 1', 'limit = parts + 0'))
        emit('ArchFlow_bpgTrees', ('BindProgram', 'if ok == 0 goto bad\nname = addr bpgImport',
                                  'if ok == 2 goto bad\nname = addr bpgImport'))

        release = self.admitted_binder(self.proof_order('BindRelease'), [
            'ArchFlow_bindRelease', 'ArchFlow_bindRelease_check', 'ArchFlow_rcuSights_focus'])
        release('ArchFlow_bindRelease', ('BindRelease', 'parts > 320', 'parts > 321'))
        release('ArchFlow_bindRelease_check', ('BindRelease', 'h = parts - h', 'h = parts + h'))
        release('ArchFlow_rcuSights_focus', ('BindRelease', 'focus:\np = i * 8',
                                            'focus:\np = 17 - i\np = p * 8'))

    def test_panel_order(self):
        # The two order certificates keep the original global panel indices.
        # Alter the boundary in both source and plan: the independent laws
        # must still reject a missing or repeated panel on either side.
        tree = self.admitted_binder(self.proof_order('BindSequence'), [
            'ArchFlow_bindSequence', 'ArchFlow_bsqHypotheses_hyps', 'ArchFlow_bsqTree_pair',
            'ArchFlow_bsqSection', 'ArchFlow_bsqPair', 'ArchLaw_sqPairTransfer'])
        tree('ArchFlow_bindSequence', ('BindSequence', 'call bsqPair out tab parts',
                                       'call bsqPair out tab count'))
        tree('ArchFlow_bsqSection', ('BindSequence', 'bsqTree out tab first n 2',
                                     'bsqTree out tab first n 1'))
        tree('ArchFlow_bsqPair', ('BindSequence', 'bsqSection out tab 1 parts title',
                                  'bsqSection out tab 2 parts title'))
        gap = ('BindSequence', 'first = left + 1', 'first = left + 2')
        tree('ArchFlow_bsqPair', gap)
        tree('sqPairTransfer', gap, ('BindSequenceFlow', 'let first := plus left (lit 0x1)',
                                     'let first := plus left (lit 0x2)'))
        tree('ArchFlow_bsqTree_pair', ('BindSequence', 'bsqTree out tab j right m',
                                       'bsqTree out tab i right m'))
        tree('ArchFlow_bsqHypotheses_hyps',
             ('BindSequence', 'bsqArg\nout = call bindText out s\nout = call bindNumber out i',
              'bsqArg\nout = call bindText out s\nout = call bindNumber out parts'))

        apply = self.admitted_binder(self.proof_order('BindUnified'), [
            'ArchFlow_bindUnified', 'ArchFlow_bcuPhysical_order', 'ArchFlow_bcuQueues_loop',
            'ArchFlow_bcuHead_take', 'ArchFlow_bcuFold', 'ArchFlow_bcuRange',
            'ArchFlow_bcuTight_again', 'ArchFlow_bcuTight_copy', 'ArchFlow_bcuReceiver',
            'ArchFlow_bcuOrdered', 'ArchLaw_cuOrder'])
        apply('ArchFlow_bcuHead_take', ('BindUnified', 'out = call bptGet out kind i',
                                       'out = call bptGet out kind bound'))
        apply('ArchFlow_bcuHead_take', ('BindUnified', 'out = call bgChar out 32\nused = used + 1',
                                       'out = call bgChar out 10\nused = used + 1'))
        apply('ArchFlow_bindUnified', ('BindUnified', 'tab = tab + 900000', 'tab = tab + 900008'))
        apply('ArchFlow_bindUnified', ('BindUnified', 'if ok == 0 goto bad\nb = parts + 1',
                                       'if ok == 1 goto bad\nb = parts + 1'))
        apply('ArchFlow_bcuPhysical_order', ('BindUnified', 's = s + 900000', 's = s + 900008'))
        apply('ArchFlow_bcuQueues_loop', ('BindUnified', 'bsqQueue out tab i', 'bsqQueue out tab parts'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', 'left < 3 goto copy', 'left < 2 goto copy'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', 'left != 0x203a', 'left != 0x203d'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', 'left < 15 goto colon', 'left < 14 goto colon'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', 'load64 src 3', 'load64 src 2'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', '0x2974706972635347', '0x2974706972635348'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', '0x2820 goto colon', '0x2920 goto colon'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', '0x5371 goto group', '0x5271 goto group'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', '0x4671 goto colon', '0x4571 goto colon'))
        apply('ArchFlow_bcuTight_again', ('BindUnified', 'src = src + 12', 'src = src + 13'))
        apply('ArchFlow_bcuTight_copy', ('BindUnified', 'store8 p c', 'store8 p 32'))
        apply('ArchFlow_bcuReceiver', ('BindUnified', 'bcuTree out m b s', 'bcuTree out 1 b s'))
        apply('ArchFlow_bcuFold', ('BindUnified', 'bcuFold out tab mid endAt',
                                  'bcuFold out tab lo endAt'))
        apply('ArchFlow_bcuRange', ('BindUnified', 'bcuQueues out tab lo hi',
                                   'bcuQueues out tab 1 hi'))
        apply('ArchFlow_bcuOrdered', ('BindUnified', 'bcuFold out tab first stop',
                                     'bcuFold out tab first parts'))
        overlap = ('BindUnified', 'first = left + 1', 'first = left + 0')
        apply('ArchFlow_bcuOrdered', overlap)
        apply('cuOrder', overlap, ('BindUnifiedFlow', 'let start := plus half one;',
                                   'let start := plus half (lit 0x0);'))

    def test_sector_split(self):
        # Keep the plans in sync with deliberate off-by-one and duplicate
        # halves. The independent emission and application laws must reject
        # them, before checking any generated theorem or writing assembly.
        emit = self.admitted_binder(self.proof_order('BindSegment'), [
            'ArchFlow_bindSegment', 'ArchLaw_sgSplit'])
        gap = ('BindSegment', 'm = m + 1\ns = addr bsgRight', 'm = m + 2\ns = addr bsgRight')
        emit('ArchFlow_bindSegment', gap)
        emit('sgSplit', gap, ('BindSegmentFlow', 'plus m7 (lit 0x1)', 'plus m7 (lit 0x2)'))
        emit('sgSplit', ('BindSegment', 'bsgPart p sectors 1 m s', 'bsgPart p sectors 1 count s'),
             ('BindSegmentFlow', 'm7 bsgHead', 'count bsgHead'))
        emit('sgSplit', ('BindSegment', 'if count == 1 goto finish', 'if count == 2 goto finish'),
             ('BindSegmentFlow', 'eq count (lit 0x1)', 'eq count (lit 0x2)'))

        use = self.admitted_binder(self.proof_order('BindUnified'), [
            'ArchFlow_bcuPhysical', 'ArchLaw_cuSplit'])
        overlap = ('BindUnified', 'm = m + 1\ns = addr bcuRight', 'm = m + 0\ns = addr bcuRight')
        use('ArchFlow_bcuPhysical', overlap)
        use('cuSplit', overlap, ('BindUnifiedFlow', 'plus m4 (lit 0x1)', 'plus m4 (lit 0x0)'))
        use('cuSplit', ('BindUnified', 'bsgJoinHead out sectors 1 m n', 'bsgJoinHead out sectors 1 n n'),
            ('BindUnifiedFlow', 'm4 n (fun (out5', 'n n (fun (out5'))
        use('cuSplit', ('BindUnified', 'bcuUse out sectors m n s', 'bcuUse out sectors 1 n s'),
            ('BindUnifiedFlow', 'out8 sectors (plus m4 (lit 0x1)) n bcuRight',
             'out8 sectors (lit 0x1) n bcuRight'))

    def test_br_low_regions(self):
        flow = "ArchFlow_brLow"
        challenge = self.admitted_binder(self.proof_order("BindRates"), [flow])
        for old, new in [
            ("brAppend p s region", "brAppend p s pc"),
            ("region = region - 16", "region = region - 15"),
            ("region = region - 16\n", ""),
            ("region < 16", "region < 17"),
            ("region > 22", "region > 21"),
            ("region = pc >> 16", "region = pc >> 8"),
            ("pc = pc >> 8\np = call bgByte p pc",
             "pc = pc >> 8\np = call bgByte p b"),
        ]:
            with self.subTest(change=new):
                challenge(flow, ("BindRates", old, new))

        # Keep the expected bytes independent of the spelling definitions.
        witnesses = ["import StackSpelling\n"]
        cases = []
        for name, high, wrong in [
            ("R0", "b10", "b11"), ("R1", "b11", "b12"),
            ("R2", "b12", "b13"), ("R3", "b13", "b14"),
            ("R4", "b14", "b15"), ("R5", "b15", "b16"),
            ("R6", "b16", "b10"),
        ]:
            theorem = f"regionBytes{name}"
            witnesses.append(
                f"theorem {theorem} (P : XTape -> Prop) "
                f"(h : P (zL b12 b11 {high})) : P ({name} b12 b11) := h\n")
            # Match the definition too: a wrong byte can duplicate a neighbor.
            prefix = f"def {name} (lo mid : XByte) : XTape := zL "
            for replacement in (f"lo mid {wrong}", f"mid lo {high}"):
                cases.append(("RegionWitness", "StackSpelling", prefix + f"lo mid {high}",
                              prefix + replacement, theorem))
        (self.work / "RegionWitness.form").write_text("".join(witnesses))
        self.check_mutations(cases)

    def test_br_generated_flow(self):
        # ZGenerated checks counts and fee, not PC or ABI identity. Catch
        # wrong references at the source, independently of endpoint proofs.
        receipt, code = 'ArchFlow_brReceipt', 'ArchFlow_brCode'
        challenge = self.admitted_binder(self.proof_order('BindRates'), [receipt, code])
        for flow, old, new in [
            (receipt, 'addr brGen\np = call brAppend p s pc',
             'addr brGen\np = call brAppend p s need'),
            (receipt, 'brAppend p s frame\np = call brAppend p s need',
             'brAppend p s need\np = call brAppend p s frame'),
            (code, 'brReceipt pc frame n arity', 'brReceipt pc n frame arity'),
            (code, 'brReceipt pc frame n arity', 'brReceipt hi frame n arity'),
            (code, 'brReceipt pc frame n arity', 'brReceipt pc frame n n'),
        ]:
            with self.subTest(change=new):
                challenge(flow, ('BindRates', old, new))

    def test_br_generated_node(self):
        # zg reconstructs code from projections. The grade must reduce to
        # that of the original node, including its fee even for a port.
        root = 'GeneratedWitness'
        (self.work / (root + '.form')).write_text(
            'import StackSpelling\nimport LiveView\n'
            'def sampleCode : Zn := zC (R0 b10 b11) (R0 b12 b11) zTwo zFour xArg0\n'
            'theorem sampleGrade : Zg sampleCode := zg sampleCode zNTwo zNFour\n'
            'def samplePort : Zn := zPort (R0 b13 b11) zTwo xArg0\n'
            'theorem portGrade : Zg samplePort := zg samplePort zEmpty zEmpty\n')
        self.check_mutations([
            (root, root, 'zTwo zFour', 'zOne zFour', 'sampleGrade'),
            (root, root, 'zTwo zFour', 'zTwo zOne', 'sampleGrade'),
            (root, root, 'zNTwo zNFour', 'zNFour zNTwo', 'sampleGrade'),
            (root, root, 'zTwo xArg0', 'zOne xArg0', 'portGrade'),
        ])

    def test_binder_implementation(self):
        order = self.proof_order('BindMain')
        challenge = self.admitted_binder(order, ['ArchFlow_bindMain_direct', 'ArchLaw_bcPublish'])
        guard = ('BindMain', 'ok = call bstStable\nif ok == 0 goto fail',
                 'ok = call bstStable\nif sectors == 0 goto fail')
        challenge('ArchFlow_bindMain_direct', guard)
        challenge('bcPublish', guard, ('BindCommandBlockFlow', 'eq v_ok42 (lit bvZero)', 'eq v_sectors36 (lit bvZero)'))
        challenge('bcPublish',
                  ('BindMain', 'ok = call bindReview\nif ok == 0 goto fail',
                   'ok = call bindReview\nif sectors == 0 goto fail'),
                  ('BindCommandBlockFlow', 'eq v_ok46 (lit bvZero)', 'eq v_sectors36 (lit bvZero)'))

        challenge('bcPublish',
                  ('BindMain', 'ok = call bgFinish\nif ok == 0 goto fail',
                   'ok = call bgFinish\nif sectors == 0 goto fail'),
                  ('BindCommandBlockFlow', 'eq v_ok48 (lit bvZero)', 'eq v_sectors36 (lit bvZero)'))

        # Even a valid, unrelated theorem with the right name cannot
        # discharge the mandatory law.
        law = (self.work / 'BindMainLaw.form').read_text()
        _, old = law.split('theorem bcPublish : BCPublish :=')
        other = 'theorem bcPublish : forall (P : Prop), P -> P := fun (P : Prop) (h : P) => h\n'
        start = 'theorem bcPublish : BCPublish :='
        # The exit proof now calls the publication theorem directly.
        challenge('byExitRule', ('BindMainLaw', start + old, other))
        # Supply that caller with a separate copy of the original proof.
        # The profile must still check bcPublish itself at the exact type.
        challenge('ArchLaw_bcPublish',
                  ('BindMainLaw', start + old, other + '\ntheorem savedPublish : BCPublish :=' + old),
                  ('BindExit', 'bcPublish V (BXCode V S)', 'savedPublish V (BXCode V S)'))

    def test_replay_implementation(self):
        challenge = self.admitted_binder(self.proof_order('BindReplay'), [
            'ArchFlow_bvJudge_witness', 'ArchLaw_bvSound', 'ArchLaw_bvAccept', 'ArchLaw_bvLocate',
            'ArchLaw_vrTransfer', 'ArchLaw_vrSim', 'ArchLaw_vrAllocation',
            'ArchLaw_bgLinked', 'ArchLaw_bgInvocation'])
        # A checker that compares the inferred type to itself is not a
        # checker of the requested statement. Re-pin the code AND plan.
        wrong = ('BindReplay', 'bvSame actual ty 8192', 'bvSame actual actual 8192')
        challenge('ArchFlow_bvJudge_witness', wrong)
        challenge('bvIntroJudge', wrong,
                  ('BindReplayFlow', 'use_bvSame v_actual11 in_ty', 'use_bvSame v_actual11 v_actual11'))
        challenge('brReplay',
                  ('BindReplay', 'table = table + 24', 'table = table + 48'),
                  ('BindReplayFlow', 'plus in_table (lit bvStride)', 'plus in_table (lit bpDigitWord)'))

        challenge('vrTransferLaw',
                  ('BindReplay', 'bvJudge decl 16384', 'bvJudge decl 16385'),
                  ('BindReplayFlow', 'use_bvJudge in_decl (lit bvRetryLimit)',
                   'use_bvJudge in_decl (lit 0x4001)'))

    def test_complete_application(self):
        # Re-pin the implementation alone, and then the implementation
        # and its plan together. The second check must use the first
        # proof as an operand, not a flag or another accepted theorem.
        challenge = self.admitted_binder(self.proof_order('BindConclude'), [
            'ArchFlow_boRemember', 'ArchFlow_boRequire', 'ArchFlow_boShape',
            'ArchLaw_boStored', 'ArchLaw_boLinked'])
        wrong = ('BindConclude', 'bgApply producer proof report target',
                 'bgApply producer report report target')
        challenge('ArchFlow_boRequire', wrong)
        challenge('boRequireLaw', wrong, ('BindConcludeFlow', 'use_bgApply v_producer4 v_proof0',
                                          'use_bgApply v_producer4 v_report3'))
        challenge('boShapeLaw', ('BindConclude', 'bkNode 4 prior right', 'bkNode 4 report right'),
                  ('BindConcludeFlow', 'use_bkNode (lit bvFour) in_prior', 'use_bkNode (lit bvFour) in_report'))
        challenge('boStartLaw', ('BindConclude', 'bgKeep 56 name 7', 'bgKeep 64 name 7'),
                  ('BindRememberFlow', 'use_bgKeep (lit boRightWord)', 'use_bgKeep (lit boEndWord)'))
        challenge('djLinkedRule', ('BindJoinRule', 'show producer proof report', 'show producer a report'))

    def test_graft_implementation(self):
        # A shape-preserving re-pin must not rescue the wrong argument,
        # a false hit on the lookup key, or a bypass of the last guard.
        challenge = self.admitted_binder(self.proof_order('BindExports'), [
            'ArchFlow_dgName', 'ArchFlow_dgName_loop', 'ArchFlow_dgName_next',
            'ArchFlow_dgTerms', 'ArchLaw_dgLookup', 'ArchLaw_dgRoute'])
        wrong = ('BindExports', 'bgApply f a b g', 'bgApply f a a g')
        challenge('ArchFlow_dgTerms', wrong)
        challenge('dgRoute', wrong,
                  ('BindGraftFlow', 'use_bgApply v_f1 v_a4 v_b7', 'use_bgApply v_f1 v_a4 v_a4'))
        challenge('dgVisitLaw', ('BindExports', 'if k != key goto next', 'if k != k goto next'),
                  ('BindGraftFlow', 'eq v_k11 in_key', 'eq v_k11 v_k11'))
        challenge('dgVisitLaw', ('BindExports', 'if found != 0 goto bad', 'if p != 0 goto bad'),
                  ('BindGraftFlow', 'eq in_found (lit bvZero)', 'eq in_p (lit bvZero)'))
        challenge('dgSearch', ('BindExports', 'key = call bkWord name len', 'key = call bkWord name name'),
                  ('BindGraftFlow', 'use_bkWord in_name in_len', 'use_bkWord in_name in_name'))
        final = self.admitted_binder(self.proof_order('BindFinal'), ['ArchLaw_bgEndLaw'])
        final('bgEndLaw', ('BindFinal', 'if proof != 0 goto done', 'if ok != 0 goto done'),
              ('BindFinalFlow', 'eq v_proof12 (lit bvZero)', 'eq v_ok8 (lit bvZero)'))

    def test_joint_implementation(self):
        # The result must be the closed application of the three actual
        # proofs. A correct local check of the wrong term is insufficient.
        challenge = self.admitted_binder(self.proof_order('BindFinal'), [
            'ArchFlow_bgShape', 'ArchFlow_bgApply', 'ArchFlow_bgFinish',
            'ArchLaw_bgRecord', 'ArchLaw_bgRetain', 'ArchLaw_bgApplyLaw',
            'ArchLaw_bgShapeLaw', 'ArchLaw_bgEndLaw', 'ArchLaw_boYield'])
        wrong = ('BindFinal', 'bkNode 6 partial second', 'bkNode 6 partial first')
        challenge('ArchFlow_bgApply', wrong)
        challenge('boYield', wrong,
                  ('BindFinalFlow', 'v_partial0 in_second', 'v_partial0 in_first'))
        challenge('boYield', ('BindFinal', 'return proof', 'return ok'),
                  ('BindFinalFlow', 'ret v_proof2', 'ret v_ok6'))
        challenge('bgShapeLaw', ('BindFinal', 'bkThm second', 'bkThm first'),
                  ('BindFinalFlow', 'use_bkThm in_second', 'use_bkThm in_first'))
        challenge('bgEndLaw', ('BindFinal', 'goal = load64 slot 32', 'goal = load64 slot 24'),
                  ('BindFinalFlow', 'at_bgBook (lit bpSpaceWord)', 'at_bgBook (lit bvStride)'))
        challenge('bgRetain', ('BindFinal', 'store64 slot ref', 'store64 slot d'),
                  ('BindFinalFlow', 'write64 v_slot1 (lit bvZero) v_ref4', 'write64 v_slot1 (lit bvZero) v_d5'))
        challenge('bgRecord', ('BindFinal', 'bgKeep 32 name 7', 'bgKeep 24 name 7'),
                  ('BindFinalFlow', 'use_bgKeep (lit bpSpaceWord)', 'use_bgKeep (lit bvStride)'))
        self.check_mutations([
            ('BindJoined', 'BindJoinRule', 'live there eq', 'live here ep', 'boBuild'),
            ('BindJoined', 'BindJoinRule', 'decl reply trace', 'proof reply trace', 'boBuild'),
            ('BindJoined', 'BindJoined', 'bgJudged V lit (image t) plus sat less keep book -> P) =>',
             'bgJudged V lit (image s) plus sat less keep book -> P) =>', 'bgInvocation')])

    def test_memory_instance(self):
        # Recompute the dependency pin. The actual byte and word operations
        # must still implement the reader and the disjoint queue views.
        challenge = self.admitted_binder(self.proof_order('BindReview'), [
            'ArchLaw_bmReal', 'ArchLaw_byBundle'])
        challenge('bmPoint', ('BindOctets', 'q (f i) x', 'q (f p) x'))
        challenge('bmWrites', ('BindByteBus', 's (plus a o) (split x)', 's (plus a a) (split x)'))
        challenge('bmQueue', ('BindPlanes', 'q x (s q (BSZero V))', 'q p (s q (BSZero V))'))
        challenge('bmImmutable', ('BindProtection', 'let field := lit bvSixteen;', 'let field := lit bvZero;'))
        challenge('bmReal', ('BindRealized', 'choose s cur z x cell z', 'choose s cell z x cur z'))
        challenge('bmPlain', ('BindByteBus', '(at bvTwo) (at bvThree)', '(at bvTwo) (at bvTwo)'))
        challenge('bmByteStep', ('BindByteBus', 'q (split x (lit bvZero))', 'q (split a (lit bvZero))'))
        challenge('bmProjection', ('BindOctetView', 'bmByteEdit V plus sel r p o x', 'bmByteEdit V plus sel r o p x'))
        self.check_mutations([
            ('BindComplete', 'BindComplete', 'active cell cur table log',
             'active cur cell table log', 'bgPhysical')])

    def test_trial_stores(self):
        # First challenge the lowered programs. Then change the programs
        # and their plans together: the local transition proof must fail.
        local = self.admitted_binder(self.proof_order('BindFresh'), [
            'ArchFlow_bvReset', 'ArchFlow_bvNext', 'ArchLaw_dvResetLaw',
            'ArchLaw_dvNextLaw', 'ArchLaw_dvNewLaw'])
        wrong = ('BindFresh', 'store64 p quota', 'store64 p 0')
        local('ArchFlow_bvReset', wrong)
        local('dvResetLaw', wrong, ('BindFreshFlow', 'write64 at_bvQuota (lit bvZero) in_quota',
                                    'write64 at_bvQuota (lit bvZero) (lit bvZero)'))
        wrong = ('BindFresh', 'left = left - 1', 'left = depth - 1')
        local('ArchFlow_bvNext', wrong)
        local('dvNextLaw', wrong, ('BindFreshFlow', 'sat v_left2 (lit bvOne)', 'sat in_depth (lit bvOne)'))
        local('dvNewLaw', ('BindWorkPool', 'step v q (lit bvSixteen) b', 'step v q (lit bvSixteen) a'))
        rank = self.admitted_binder(self.proof_order('BindEquality'), [
            'ArchFlow_bvRank_loop', 'ArchLaw_dvAccount'])
        wrong = ('BindEquality', 'loop:\ndepth = call bvNext depth\nif depth == 0 goto rigid',
                 'loop:\ndepth = call bvNext t\nif depth == 0 goto rigid')
        rank('ArchFlow_bvRank_loop', wrong)
        rank('dvRankLaw', wrong, ('BindEqualityFlow',
                                  '  use_bvNext in_depth (fun (v_depth1 : V) =>\n    eq v_depth1',
                                  '  use_bvNext in_t (fun (v_depth1 : V) =>\n    eq v_depth1'))

    def test_lookup_visits(self):
        # The second cell is in the same frame, not free work. Re-pin the
        # concrete edit and then the matching quotation; the composed cell
        # law must still enforce the charge, provenance and recursive depth.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchFlow_bvGet', 'ArchLaw_vgPair', 'bvIntroGet', 'vrDoGet', 'dvDoGet'])
        cases = [
            ('v = call bvNext depth', 'v = call bvNext i',
             'use_bvNext v_depth0 (fun (second', 'use_bvNext v_i4 (fun (second'),
            ('if v == 0 goto bad\nif env == 0', 'if depth == 0 goto bad\nif env == 0',
             'eq second (lit bvZero)', 'eq v_depth0 (lit bvZero)'),
            ('i = i - 1\nenv = load64 env 16\nv = call bvGet',
             'i = i - 2\nenv = load64 env 16\nv = call bvGet',
             'rest := sat v_i4 (lit bvOne)', 'rest := sat v_i4 (lit 0x2)'),
            ('env = load64 env 16\nv = call bvGet', 'env = load64 env 8\nv = call bvGet',
             'read64 v_env5 (lit bvSixteen)', 'read64 v_env5 (lit bvEight)'),
            ('v = call bvGet i env depth', 'v = call bvGet i env v',
             'use_bvGet rest outer v_depth0', 'use_bvGet rest outer second')]
        for old, new, plan, changed in cases:
            with self.subTest(edit=new):
                mutation = ('BindEvaluate', old, new)
                trial('ArchFlow_bvGet', mutation)
                trial('vgPair', mutation, ('BindEvaluateFlow', plan, changed))

    def test_trial_lifetime(self):
        # A later missed write and a new field's address must refer
        # to the very same continuation and heap, not just some image.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_dvSweep', 'ArchLaw_dvCarry', 'ArchLaw_dvWindow'])
        trial('dvWindowBack', ('BindWorkWindow', 'step s p i x base miss', 'step s p i i base miss'))
        trial('dvCarry', ('BindWorkCarry', 'back s', 'back t'))
        trial('dvLoadLaw', ('BindWorkFields', 'gaps m (back exit) a seen',
                            'gaps m (back exit) p seen'))
        trial('dvUseLaw', ('BindWorkCalls', 'other (mid exit)', 'other exit'))
        trial('dvResult', ('BindWorkProof', 'transfer r second', 'transfer l second'))
        trial('dvBegin', ('BindWorkProof', 'use y (w m) (fun', 'use y (w s) (fun'))
        trial('dvSweep', ('BindWorkAll', 'watch d quota initial reply attempt',
                          'watch d d initial reply attempt'))

    def test_trial_address(self):
        # Replay must use the finite, exact selector and zero offset of
        # this board. Rows and retries may not pick another bit relation.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), ['ArchLaw_fyBoard', 'ArchLaw_fySweep'])
        trial('fyDistinct', ('BindTrialDistinct', 'out cancel diff zero',
              'out cancel diff rise'))
        trial('fySelect', ('BindTrialWired', 'BSFinite V V s rel) bits',
              'BSFinite V V s rel) exact'))
        trial('fyBus', ('BindTrialMatched', 'pick isolated finite exact zero',
              'pick isolated exact finite zero'))
        trial('fyPrepare', ('BindTrialPrepared', 'give (bdEqual V lit bit) finite exact zero',
              'give less finite exact zero'))
        trial('fyPrepare', ('BindTrialPrepared', 'finish split watch codec',
              'finish split may codec'))
        trial('fySweep', ('BindTrialSupply', 'give bits finite exact zero',
              'give less finite exact zero'))
        trial('fySweep', ('BindTrialSupply', 'initial reply join low board',
              'image reply join low board'))

        rows = self.admitted_binder(self.proof_order('BindRole'), ['ArchLaw_drAccess'])
        rows('drProject', ('BindRowProject', 'append V lit plus zone sel s zero',
              'append V lit plus zone sel t zero'))
        rows('drProject', ('BindRowProject', 'brSelector V V sel bits finite exact',
              'brSelector V V sel less finite exact'))
        rows('drProject', ('BindRowProject', 'give sel bits s t tail pool finite exact',
              'give sel bits s t tail pool exact finite'))
        rows('drResult', ('BindRowDecision', 'zone join low sel tail pool work limit inside',
              'zone join low sel tail work pool limit inside'))

        final = self.admitted_binder(self.proof_order('BindExports'), ['ArchLaw_dmSupply', 'ArchLaw_fzLower'])
        final('fzLower', ('BindTrialObserved', 'done bits finite exact zero',
              'done less finite exact zero'))
        final('dmJudgeLaw', ('BindLastRetried', 'brSelector V V sel bits finite exact',
              'brSelector V V sel keep finite exact'))
        final('dmJudgeLaw', ('BindLastRetried', 'pass sel bits (image s) (image t)',
              'pass sel bits (image t) (image s)'))
        final('dmConcrete', ('BindLastActual', 'tail arena work limit end room chain cells',
              'tail work arena limit end room chain cells'))

    def test_trial_wiring(self):
        # Derive the collision-free eight-lane board, cold start and
        # carried trials; distinguish bad terms from stale input pins.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_fyBoard', 'ArchLaw_fyBoot', 'ArchLaw_fySweep'])
        trial('fyAdvance', ('BindTrialDigit', 'step p i (fun',
              'step p p (fun'))
        trial('fyLane', ('BindTrialLanes', 'f h5;',
              'f h4;'))
        trial('fyNoAlias', ('BindTrialApart', 'cancel i p a',
              'cancel i a p'))
        trial('fyDistinct', ('BindTrialDistinct', 'at p hp j hj',
              'at a ha j hj'))
        trial('fySelect', ('BindTrialWired', '(lit bvOne) apart',
              '(lit bvZero) apart'))
        trial('fyBus', ('BindTrialMatched', 'fyAligned V lit low))',
              'fyAligned V lit inc))'))
        trial('fyCold', ('BindTrialCold', 'inc low bit join split sel laws pins',
              'inc inc bit join split sel laws pins'))
        trial('fyPrepare', ('BindTrialPrepared', 'image tail pool work limit may watch d quota initial reply;',
              'initial tail pool work limit may watch d quota initial reply;'))
        trial('fyBoard', ('BindTrialSocket', 'bdHardware bmDecide brSelector',
              'bdHardware bmDecide bmDecide'))
        trial('fySweep', ('BindTrialSupply', 'initial reply join low run P',
              'image reply join low run P'))
        trial('fyBoot', ('BindTrialSupply', 'fyCold fyBoard fxBoardLaw',
              'fyCold fyBoard fyBoard'))

    def test_scratch_capacity(self):
        # The stride, outer capacity, and starting cursor must be for
        # the very same allocation. The failure arm needs no next slot.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_fgCapacity', 'ArchLaw_fxMore', 'ArchLaw_fxAccount'])
        trial('fgWeak', ('BindScratchWeak', 'climb a b ab below',
              'climb a a ab below'))
        trial('fgBack', ('BindScratchBack', 'climb b a ba below',
              'climb a a ba below'))
        trial('fgFit', ('BindScratchFit', 'lower v u hv h',
              'lower v v hv h'))
        trial('fgClimbLaw', ('BindScratchClimb', 'atY x xy w step',
              'atY x xy x step'))
        trial('fgInner', ('BindScratchInner', 'oe h eh hw',
              'oe e eh hw'))
        trial('fgWhole', ('BindScratchWhole', 'cap limit n at below',
              'cap limit w at below'))
        trial('fgWhole', ('BindScratchWhole', 'w (inc w) small larger',
              'w (inc w) larger larger'))
        trial('fgBound', ('BindScratchBound', 'd outer fin n here',
              'd outer fin cap here'))
        trial('fxNewLaw', ('BindTrialNew', 'amount V lit plus less (src h)',
              'amount V lit plus less h'))
        trial('fgBound', ('BindScratchScale', 'grid cap -> P',
              'grid z -> P'))
        trial('fxNewLaw', ('BindTrialActions', 'less n (lit bvPoolLimit) -> fgScale',
              'less n h -> fgScale'))

    def test_trial_selector(self):
        # Use the byte board for reset, then check the same selector
        # in all recursive calls (the flat reference uses an explicit pair).
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_fgBegin', 'ArchLaw_fxAccount', 'ArchLaw_fxSweep',
            'ArchLaw_fyBoot', 'ArchLaw_fySweep', 'ArchLaw_dvSweep'])
        trial('fxAccount', ('BindWorkAll', 'away p q x y different',
              'away p q y x different'))
        trial('fxAccount', ('BindWorkAll', 's reply attempt hit miss I J',
              's reply attempt miss hit I J'))
        trial('dvFold', ('BindWorkFold', 'back gaps hit miss opJudge',
              'back gaps miss hit opJudge'))
        trial('dvDoJudge', ('BindWorkReplay', 'sel may ready hit miss tail',
              'sel may ready miss hit tail'))
        trial('fgOpenLaw', ('BindScratchOpen', '(image t) hit miss init proof',
              '(image t) miss hit init proof'))
        trial('fxSweep', ('BindTrialSweep', 'attempt select start I edit',
              'attempt apart start I edit'))
        trial('fyCold', ('BindTrialCold', 'start reply attempt select',
              'start reply attempt isolated'))
        trial('dvSweep', ('BindWorkAll', 'watch d quota initial reply attempt select',
              'watch d quota initial reply attempt edit'))

    def test_trial_word_laws(self):
        # Reset carries the board selector laws through the entire attempt.
        # Allocation recovers arithmetic only after the capacity check.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_fgAllocation', 'ArchLaw_fgPaid', 'ArchLaw_fxMore', 'ArchLaw_fxAccount'])
        trial('fgArithmetic', ('BindScratchNumbers', 'sums V z inc plus reach',
              'sums V e inc plus reach'))
        trial('fgArithmetic', ('BindScratchNumbers', 'order V z inc reach',
              'order V w inc reach'))
        trial('fgArithmetic', ('BindScratchNumbers',
              'hit miss strict trans zero assoc cancel',
              'hit miss strict trans zero assoc assoc'))
        trial('fgOpenLaw', ('BindScratchOpen', 'pack endGood hit miss now',
              'pack endGood miss hit now'))
        trial('fgFund', ('BindScratchFund', 'may watch h pool a;',
              'may watch h pool p;'))
        trial('fgFund', ('BindScratchFund', 'k valid hit miss fresh',
              'k valid miss hit fresh'))
        trial('fgFund', ('BindScratchFund', 'k miss paid limit',
              'k hit paid limit'))
        trial('fgDebit', ('BindScratchPayDebit', 'h pool slot s outside apart bound',
              'h pool slot next outside apart bound'))
        trial('fgGrants', ('BindScratchGrants', 'room -> fgWords',
              'less q (lit bvPoolLimit) -> fgWords'))
        trial('fgEnd', ('BindScratchExit', 'sites V lit plus less sel pool n words',
              'sites V lit plus less sel pool r words'))
        trial('fxNewLaw', ('BindTrialNew', 'sel hit miss (scale fits)',
              'sel miss hit (scale fits)'))
        trial('fxNewLaw', ('BindTrialNew', 'advance V lit plus less sel tail pool k a b src r dst',
              'advance V lit plus less sel tail pool k b a src r dst'))
        trial('fxNewLaw', ('BindTrialNew', 'sel may watch h pool (src h) (words fits)',
              'sel may watch h pool (dst h) (words fits)'))
        trial('dvBegin', ('BindWorkProof', 'fgLive V S bus lit plus less sel ptr',
              'fgLive V S bus lit plus less sel (lit bvZero)'))

    def test_cursor_history(self):
        # Begin from the actual reset, not an assumed aligned cursor.
        # Challenge successful and exhausted allocation separately.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_fgBegin', 'ArchLaw_fgAccess', 'ArchLaw_fxMore', 'ArchLaw_fxAccount'])
        trial('fgZero', ('BindScratchZero', 'hit h z (m h)',
              'hit h q (m h)'))
        trial('fgZero', ('BindScratchZero', 'miss h (plus work z) dw budget',
              'miss h (plus work z) dw q'))
        trial('fgZero', ('BindScratchZero', 'miss h (plus limit z) dl q',
              'miss h (plus limit z) dl budget'))
        trial('fgOpenLaw', ('BindScratchOpen', '(image s) x (image t) hit miss init proof',
              '(image s) x (image s) hit miss init proof'))
        trial('fgFund', ('BindScratchFund', 'miss h a diff x',
              'miss h a diff i'))
        trial('fgPowerLaw', ('BindScratchPower', 'sel may watch tail pool write',
              'sel may watch tail tail write'))
        trial('fgProgress', ('BindScratchProgress', 'step n fits (p I base step)',
              'step z fits (p I base step)'))
        trial('fgProgress', ('BindScratchProgress', 'hit h next (w h)',
              'hit h n (w h)'))
        trial('fgProgress', ('BindScratchProgress', 'done (goal t) (fun (heap : BCIdent H s t)',
              'done (goal s) (fun (heap : BCIdent H s t)'))
        trial('fxNewLaw', ('BindTrialNew', 'src r dst words current',
              'src r src words current'))
        trial('dvReserveLaw', ('BindWorkProof', 'ready tail pool tag a b;',
              'ready pool tail tag a b;'))
        trial('dvBegin', ('BindWorkProof', 'link s y m first start',
              'link s y t first start'))

    def test_meter_scope(self):
        # A debit may not consume the allocator cursor or invalidate
        # a saved field. Use both the ordinary and the probe store.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_fgPaid', 'ArchLaw_fxCharge', 'ArchLaw_fxAccount'])
        trial('fgPrivate', ('BindScratchPayPrivate', 'apart i (bound i live)',
              'apart i (bound h live)'))
        trial('fgStable', ('BindScratchPayStable', 'miss h (plus p i)',
              'miss h (plus p x)'))
        trial('fgDebit', ('BindScratchPayDebit', 's p i x miss skip',
              's p i i miss skip'))
        trial('fxLocalLaw', ('BindTrialStore', 'tail pool h p i x meter',
              'tail pool h p i i meter'))
        trial('dvStoreLaw', ('BindWorkStores', 'tail pool m p i x rate',
              'tail pool m i p x rate'))
        trial('fxNextLaw', ('BindTrialNext', 'lit less tail pool stores work z',
              'lit less pool tail stores work z'))
        trial('fxRankLaw', ('BindTrialRank', 'tail pool work q ready',
              'tail tail work q ready'))
        trial('dvDoProbe', ('BindWorkEquality', 'edit back lit less tail pool (fgSpend',
              'edit back lit less tail work (fgSpend'))

    def test_scratch_window(self):
        # Old-prefix safety and the three exit reads are derived facts.
        # No post-state, or list of approved writes, is supplied here.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), ['ArchLaw_fxMore'])
        trial('fgSites', ('BindScratchSites', 'assoc pool n s',
              'assoc pool n e'))
        trial('fgHead', ('BindScratchHeader', 'gap w win sw',
              'gap v win sw'))
        trial('fgCarry', ('BindScratchMove', 'unpack s a old',
              'unpack t a old'))
        trial('fgProtect', ('BindScratchProtect', 'cancel pool j i',
              'cancel pool i j'))
        trial('fgStore', ('BindScratchStore', 'miss h u',
              'miss p u'))
        trial('fgTick', ('BindScratchTick', 'off i (bound i',
              'off n (bound i'))
        trial('fgGrants', ('BindScratchGrants', 'field d b v words',
              'field d a v words'))
        trial('fgEnd', ('BindScratchExit', 'hit h next (w h)',
              'hit h n (w h)'))

    def test_trial_bytes(self):
        # Project stores, missed reads, calls, work debits and fresh
        # allocations from the same runs. Re-signing a different word or
        # byte image must fail at that proof, not at a stale digest.
        trial = self.admitted_binder(self.proof_order('BindEvaluate'), [
            'ArchLaw_fxAccount', 'ArchLaw_fxBoardLaw', 'ArchLaw_fxSweep',
            'ArchLaw_fxStart', 'ArchLaw_fxCharge', 'ArchLaw_fxLevel', 'ArchLaw_fxMore'])
        trial('fxHit', ('BindTrialHit', 'select b a (split x)',
              'select b a (split a)'))
        trial('fxMiss', ('BindTrialMiss', 'sep i j storeLane readLane',
              'sep j i storeLane readLane'))
        trial('fxThrough', ('BindTrialThrough', 'isolated a p la lp ne',
              'isolated p a lp la ne'))
        trial('fxHardware', ('BindTrialHardware', 'select isolated s a x clean ok',
              'select isolated s a a clean ok'))
        trial('fxPeekLaw', ('BindTrialFetch', 'read s (plus p i) good legal',
              'read s (plus p p) good legal'))
        trial('fxUse', ('BindTrialFetch', 'join v (fxImage V S bus u) first tail',
              'join v (fxImage V S bus s) first tail'))
        trial('fxSaveLaw', ('BindTrialStore', 'stores s (plus p i) x good legal',
              'stores s (plus p i) i good legal'))
        trial('fxResetLaw', ('BindTrialReset', 'step limit z q a b',
              'step limit z n a b'))
        trial('fxNextLaw', ('BindTrialNext', 'tail pool stores work z (sat n one)',
              'tail pool stores work z (sat d one)'))
        trial('fxRankLaw', ('BindTrialRank', 'jump (Rword a d) s x t',
              'jump (Rword d a) s x t'))
        trial('fxAllocLaw', ('BindTrialSlot', 'q (lit bvSixteen) b lt rt',
              'q (lit bvSixteen) a lt rt'))
        trial('fxNewLaw', ('BindTrialNew', 'words layout safe projected',
              'words layout safe step'))
        trial('fxAccount', ('BindWorkAll', 'ready t tail pool work limit may watch d quota s reply attempt',
              'ready t tail pool work limit may watch d d s reply attempt'))
        trial('fxSweep', ('BindTrialSweep', 'ready image tail pool work limit may watch d quota initial reply',
              'ready image tail pool limit work may watch d quota initial reply'))
        trial('fxSweep', ('BindTrialSweep', 'ready image tail pool work limit may watch d quota initial reply',
              'ready image tail pool work limit may watch d quota image reply'))

    def test_paid_trials(self):
        # The observed replay must use the actual trial result, including
        # its updated scratch heap after a failed short attempt.
        rows = self.admitted_binder(self.proof_order('BindRole'), [
            'ArchLaw_drAccess', 'ArchLaw_fzFirst', 'ArchLaw_fzCell'])
        rows('drProject', ('BindRowRun', 'sel t tail pool work limit (drSafe',
                           'sel s tail pool work limit (drSafe'))
        rows('drProject', ('BindRowRun', 'sel t tail pool work limit (drSafe',
                           'sel t tail pool work work (drSafe'))
        rows('drStepRead', ('BindRowScan', '(fxRam V s) (plus p i)',
              '(fxRam V s) (plus p p)'))
        rows('drStepRead', ('BindRowScan', '(fxRam V s) (plus p i)',
              '(fxLine V s) (plus p i)'))
        rows('fzFirst', ('BindRowBegin', 'before p i)))',
              'before p p)))'))
        rows('fzCell', ('BindRowCell', 'clean (plus p i) aligned',
              'clean (plus p p) aligned'))
        rows('drProject', ('BindRowProject', 'pack exit stable',
              'pack entry stable'))
        rows('drLast', ('BindRowLast', 'fxRam V s) (plus p i);',
              'fxRam V s) (plus p z);'))
        rows('drStepRead', ('BindRowStep', 'cell V lit load plus zone join low s p i ok',
              'cell V lit load plus zone join low s p p ok'))
        rows('drResult', ('BindRowDecision', 'first V lit load plus zone join low before image',
              'first V lit load plus zone join low (fxLine V s) image'))
        rows('drRetry', ('BindRowRetry', 'pass d limit m b u', 'pass d limit s b u'))
        rows('drAppend', ('BindRowAppend', 'step s q (lit bvZero) x', 'step s q (lit bvZero) p'))
        rows('drStep', ('BindRowStep', '(a take p m) (give z)', '(a take p n) (give z)'))
        rows('drLoops', ('BindRowLoop', 'sat mul less keep zone join low test a b valid',
                         'sat mul less zone zone join low test a b valid'))
        rows('drResult', ('BindRowDecision', 'ex rt test scan b role table n',
                          'ex rt test scan b role table role'))
        rows('drAccess', ('BindRowProof', '(drWeaken machine result)', '(drWeaken machine protect)'))
        self.check_mutations([
            ('BindPackage', 'BindPackage', '(djMachine guide) project (djReader guide)',
             '(djMachine guide) forget (djReader guide)', 'boCompose')])

    def test_trial_attachment(self):
        # Both counters and the input of the retry must agree with the
        # exact application. A grammar proof is not a machine proof.
        calls = self.admitted_binder(self.proof_order('BindEvaluate'), ['ArchLaw_dvSweep'])
        calls('dvDoProbe', ('BindWorkEquality', 'step limit work inX', 'step work limit inX'))
        calls('dvFold', ('BindWorkFold', 'dvDoJudge V S bus lit plus sat less sel ready image tail pool work limit',
                         'dvDoJudge V S bus lit plus sat less sel ready image tail pool limit work'))
        pair = self.admitted_binder(self.proof_order('BindReindex'), ['ArchLaw_diCombine'])
        pair('diCombine', ('BindMacroReceipt', '(diReader opened project) sweep',
                           '(diReader opened project) project'))
        final = self.admitted_binder(self.proof_order('BindExports'), ['ArchLaw_dmSupply', 'ArchLaw_fzLower'])
        final('fzLower', ('BindTrialObserved', 'fit V lit plus sat less sel (fxPair V image after)',
              'fit V lit plus sat less sel (fxPair V image before)'))
        final('dmJudgeLaw', ('BindLastRetried', 'tail arena work limit may d q (image s) v executed',
                              'tail arena work limit may d q (image t) v executed'))
        final('dmJudgeLaw', ('BindLastRetried', 'prior I start scratch intern', 'prior I start intern scratch'))

    def test_heap_implementation(self):
        challenge = self.admitted_binder(self.proof_order('BindFresh'), [
            'ArchFlow_bvNew', 'ArchLaw_brFresh', 'ArchLaw_brStore'])
        wrong = ('BindFresh', 'store64 q b 16', 'store64 q a 16')
        challenge('ArchFlow_bvNew', wrong)
        challenge('brFresh', wrong,
                  ('BindFreshFlow', 'write64 v_q4 (lit bvSixteen) in_b',
                   'write64 v_q4 (lit bvSixteen) in_a'))
        self.check_mutations([
            ('BindExecution', 'BindFlatRAM', 'k (s (add p i)) s post',
             'k (s (add p p)) s post', 'vrLoadLaw')])

    def test_scope_implementation(self):
        # Reuse of an arbitrary stale hint must not produce a forward
        # reference. Check depth, both fields, and the table walk too.
        challenge = self.admitted_binder(self.proof_order('BindClosed'), [
            'ArchFlow_bwPrior', 'ArchFlow_bwVisit_binder', 'ArchLaw_bwSeal'])
        stale = ('BindClosed', 'if ref != p goto bad', 'if ref != ref goto bad')
        challenge('ArchFlow_bwPrior', stale)
        # An aligned future node is inside the arena, but not yet allocated.
        future = ('BindClosed', 'if off >= bytes goto bad', 'if low >= bytes goto bad')
        challenge('ArchFlow_bwResident', future)
        challenge('bwAddrLaw', future,
                  ('BindClosedFlow', 'lt v_off3 v_bytes10', 'lt v_low5 v_bytes10'))
        challenge('bwAddrLaw', ('BindClosed', 'if count > 8388608 goto bad',
                                'if off > 8388608 goto bad'),
                  ('BindClosedFlow', 'lt (lit bvProofLimit) v_count8',
                   'lt (lit bvProofLimit) v_off3'))
        challenge('bwBackLaw', stale, ('BindClosedFlow', 'eq v_ref5 in_p', 'eq v_ref5 v_ref5'))
        challenge('bwInspect',
                  ('BindClosed', 'inner = depth + 1', 'inner = room + 1'),
                  ('BindClosedFlow', 'plus in_depth (lit bvOne)', 'plus in_room (lit bvOne)'))
        challenge('bwEntryStep',
                  ('BindClosed', 'bwVisit body table i', 'bwVisit ty table i'),
                  ('BindClosedFlow', 'use_bwVisit v_body15', 'use_bwVisit v_ty14'))
        challenge('bwLoopStep',
                  ('BindClosed', 'i = i + 1', 'i = n + 1'),
                  ('BindClosedFlow', 'plus in_i (lit bvOne)', 'plus in_n (lit bvOne)'))

    def test_reader_application(self):
        # Even equal-arity branches are distinct in the combined proof.
        self.check_mutations([
            ('BindRouting', 'BindStepTable', '=> p_bqqTerm a b c',
             '=> p_bqqParams a b c', 'bpChosen'),
            ('BindRouting', 'BindStepTable', 'pick p_bqqTake p_bklSame p_bqqParams p_bqqTerm',
             'pick p_bqqTake p_bklSame p_bqqTerm p_bqqParams', 'bpSelects'),
            ('BindRouting', 'BindAddresses', 'cur at_bqqDomains at_bqqSlots credit cell',
             'cur at_bqqSlots at_bqqDomains credit cell', 'bpAddresses'),
        ])

    def test_rebuild_implementation(self):
        challenge = self.admitted_binder(self.proof_order('BindRebuild'), [
            'ArchFlow_bqqCheckDecl', 'ArchLaw_bqBasic', 'ArchLaw_bqDecl', 'ArchLaw_bqRebuild', 'ArchLaw_bqFold'])
        challenge('bqDecl',
                  ('BindRebuild', 'if body != t goto bad', 'if body != body goto bad'),
                  ('BindRebuildFlow', 'eq v_body33 v_t35', 'eq v_body33 v_body33'))
        challenge('bqBasic',
                  ('BindRebuild', 'if cursor == 0 goto bad', 'if cursor == 1 goto bad'),
                  ('BindRebuildFlow', 'eq v_cursor1 (lit bvZero)', 'eq v_cursor1 (lit bvOne)'))
        challenge('bqFold',
                  ('BindRebuild', 'if now != old goto bad', 'if now != now goto bad'),
                  ('BindRebuildFlow', 'eq v_now23 v_old12', 'eq v_now23 v_now23'))

    def test_grammar_index(self):
        # Strengthen the receipt at its own address, count and source.
        # Neither another proof nor another successful job can supply it.
        self.check_mutations([
            ('BindCertificate', 'BindCertificate', 'extend u n (plus j (lit bySource)) paid',
             'extend u size (plus j (lit bySource)) paid', 'bgDeliver'),
            ('BindCertificate', 'BindCertificate', 'extend u n (plus j (lit bySource)) paid',
             'extend u n j paid', 'bgDeliver'),
            ('BindGeneral', 'BindGeneral', 'valid u (btZero V lit plus sat mul less layout)',
             'valid u (btZero V lit sat plus mul less layout)', 'bgOnJob'),
            ('BindGraftEnd', 'BindGraftEnd', 'keep result grammar final t nf',
             'keep proof grammar final t nf', 'dgFinish'),
            ('BindGraftTrial', 'BindGraftTrial', 'piece publication f grammar target prior first',
             'piece publication g grammar target prior first', 'djLine'),
            ('BindGraftTrial', 'BindGraftTrial', 'piece prior h i goal result checked',
             'piece prior i i goal result checked', 'djLine'),
            ('BindFrameInstall', 'BindFrameInstall', 'carry basis zero codec addLaw splitLaw selectLaw',
             'carry basis zero codec addLaw splitLaw splitLaw', 'fjInstall'),
        ])

    def test_joint_language(self):
        # The second proof must survive boRequire, the fourth must reach
        # djSeal, and its language argument must also index the goal.
        give = self.admitted_binder(self.proof_order('BindConclude'), ['ArchLaw_boLinked'])
        give('boRequireLaw', ('BindConclude', 'report target\nif ok == 0 goto bad\nreturn ok',
                              'report target\nif ok == 0 goto bad\nreturn 1'),
             ('BindConcludeFlow', 'ret v_ok9', 'ret (lit bvOne)'))
        select = self.admitted_binder(self.proof_order('BindFinal'), [
            'ArchLaw_bgEndLaw'])
        select('bgEndLaw', ('BindFinal', 'djSeal ok proof', 'djSeal ok ok'),
               ('BindFinalFlow', 'use_djSeal v_ok8 v_proof10', 'use_djSeal v_ok8 v_ok8'))
        join = self.admitted_binder(self.proof_order('BindExports'), [
            'ArchFlow_djSeal', 'ArchLaw_djRoute'])
        wrong = ('BindExports', 'bgApply publication spec grammar goal',
                 'bgApply publication spec publication goal')
        join('ArchFlow_djSeal', wrong)
        join('djRoute', wrong, ('BindGraftFlow', 'v_spec1 in_grammar v_goal6',
                                'v_spec1 in_publication v_goal6'))
        join('djRoute', ('BindExports', 'bkNode 6 claim spec', 'bkNode 6 claim claim'),
             ('BindGraftFlow', 'v_claim4 v_spec1', 'v_claim4 v_claim4'))

        wrong = ('BindExports', 'bgApply proof port device target',
                 'bgApply proof port port target')
        join('ArchFlow_djSeal', wrong)
        join('djRoute', wrong, ('BindGraftFlow', 'v_port11 v_device14 v_target21',
                                'v_port11 v_port11 v_target21'))
        join('djRoute', ('BindExports', 'bkNode 6 partial port', 'bkNode 6 partial spec'),
             ('BindGraftFlow', 'v_partial19 v_port11', 'v_partial19 v_spec1'))

    def test_expansion(self):
        # A source expansion is one stateful call, not an independent
        # successful parse or a different sequence of generated terms.
        self.check_mutations([
            ('BindMacroReceipt', 'BindMacroLanguage', 'introCase a b c d s v t run',
             'introCase a b c d s v s run', 'diReader'),
            ('BindMacroBatches', 'BindMacroBatches', 'mark x y buf',
             'mark y x buf', 'diBatches'),
            ('BindMacroProjection', 'BindMacroProjection', 'okExpand a b c d s',
             'okExpand b a c d s', 'diFold'),
            ('BindMacroProof', 'BindMacroProof', 'diEmitArgStep diEmitRuleStep',
             'diEmitRuleStep diEmitArgStep', 'diProject'),
            ('BindMacroRows', 'BindMacroRows', 'hn d stop family owner base row b total',
             'hn d stop family owner base row b b', 'diFieldsNamesStep'),
            ('BindMacroConstructorBody', 'BindMacroConstructorBody', 'okApply row top c m',
             'okApply row top row m', 'diEmitRuleStep'),
            ('BindMacroInput', 'BindMacroInput', 'scan stop out limit q family n s v t jump',
             'scan stop limit out q family n s v t jump', 'diExpandNextStep'),
            ('BindMacroIntro', 'BindMacroIntro', 'put s base (lit bvStride) a',
             'put s base (lit bvStride) p', 'diParseIndexStep'),
            ('BindMacroDepth', 'BindMacroDepth', 'hn p stop family owner flag d a k m v t r',
             'hn p stop family owner flag a d k m v t r', 'diTermLoopStep'),
            ('BindMacroConstructor', 'BindMacroConstructor', 'hr family stop base p next owner m',
             'hr family stop base p owner next m', 'diParseUniqueStep'),
            ('BindGraftLine', 'BindGraftLine', 'earlier g result last',
             'earlier c result last', 'dgLine'),
        ])

    def test_expansion_implementation(self):
        emit = self.admitted_binder(self.proof_order('BindFoldText'), [
            'ArchFlow_bqqIEmit_rule', 'ArchLaw_diProject', 'ArchLaw_diApplied'])
        change = ('BindFoldText', 'call bqqIApply row top c', 'call bqqIApply row top row')
        emit('ArchFlow_bqqIEmit_rule', change)
        emit('diEmitRuleStep', change,
             ('BindFoldTextFlow', 'use_bqqIApply v_row46 in_top in_c',
              'use_bqqIApply v_row46 in_top v_row46'))
        join = self.admitted_binder(self.proof_order('BindExports'), [
            'ArchFlow_dgMacros', 'ArchLaw_dgRoute', 'ArchLaw_dkRoute'])
        join('dgRoute', ('BindExports', 'dgMacros proof g', 'dgMacros proof c'),
             ('BindGraftFlow', 'use_dgMacros v_proof17 v_g13', 'use_dgMacros v_proof17 v_c10'))
        join('dkRoute', ('BindExports', 'bgApply f earlier b g', 'bgApply f prior b g'),
             ('BindGraftFlow', 'use_bgApply v_f1 in_earlier v_b4', 'use_bgApply v_f1 in_prior v_b4'))
        join('dkRoute', ('BindExports', 'boShape f prior b c', 'boShape f earlier b c'),
             ('BindGraftFlow', 'use_boShape v_f1 in_prior v_b4', 'use_boShape v_f1 in_earlier v_b4'))

    def test_grammar(self):
        # Every term subcall must belong to this run, with the actual
        # operands and returned state. Require the named type error.
        self.check_mutations([
            ('BindTermProof', 'BindTermProof', 'dlTreeStep dlCloseStep',
             'dlTreeStep dlLevelStep', 'dtProject'),
            ('BindTermReceipt', 'BindTermReceipt', 'okParams okTerm okWrap opened',
             'okTerm okParams okWrap opened', 'dtClose'),
            ('BindReadScan', 'BindReadScan', 'ih tag a b slot head head s',
             'ih tag b a slot head head s', 'dnNodeStep'),
            ('BindReadNearest', 'BindReadNearest', 'shift (item w) z (gap w)',
             'shift (item w) z z', 'dsNearestStep'),
            ('BindTermGiven', 'BindTermGiven', 'make (lit bvSix) fn value w',
             'make (lit bvSix) fn body w', 'dtLocalStep'),
            ('BindWordBranches', 'BindWordBranches', 'trees high m2', 'trees low m2', 'dlTreeStep'),
            ('BindTermScope', 'BindTermScope', 'hw tag stack', 'hw tag depth', 'dtLambdaStep'),
            ('BindTermArgument', 'BindTermArgument', 'hn six f a w', 'hn six a f w', 'dtOperandStep'),
            ('BindTermInputs', 'BindTermInputs', 'okWrap a b c d s v t run',
             'okWrap a c b d s v t run', 'dtInputs'),
        ])

    def test_bound_input(self):
        # Preserve the endpoints of the file call, both lexers, and the
        # declarations (including the closure tag of a definition body).
        self.check_mutations([
            ('BindReaderCalls', 'BindReaderCalls', 'name p limit s y t call ok',
             'name p limit s y s call ok', 'ddSerial'),
            ('BindMapBatch', 'BindMapBatch', 'scan buf (sat p buf) alt', 'scan buf (sat q buf) alt', 'ddBatch'),
            ('BindMapWalk', 'BindMapWalk', 'scan src (sat p src) tok', 'scan src (sat p src) src', 'ddWalk'),
            ('BindMapBody', 'BindMapBody', 'foldMap (lit bvFive) z', 'foldMap (lit bvFour) z', 'ddBody'),
            ('BindMapEntry', 'BindMapEntry', 'value (put s cur z', 'value (put s cell z', 'ddAdapt'),
            ('BindAttached', 'BindAttached', 'entry entry read scan', 'entry entry read read', 'ddConnect'),
            ('RecheckLibraries', 'BindRecognized', 'ddConnect ddSerial', 'ddConnect ddThread', 'ddBound'),
        ])

    def test_receipt_states(self):
        # These are type-correct operands of the same index/state types.
        # A count-only induction would miss a broken intermediate state.
        self.check_mutations([
            ('BindBasicStep', 'BindBasicStep', 'use q (lit bvEight) hq', 'use q (lit bvSeven) hq', 'bxBasicLaw'),
            ('BindCompareStep', 'BindCompareStep', 'use named found parsed typed',
             'use named named parsed typed', 'bxCompareLaw'),
            ('BindExpandStep', 'BindExpandStep', 'finish r u w y k', 'finish r u u y k', 'bxExpandLaw'),
            ('BindVisit', 'BindVisit', 'endOf s t k h seen', 'endOf s s k h seen', 'bxWitness'),
            ('BindEntryStep', 'BindEntryStep', 'done p i k ty value u', 'done p i k ty value b', 'bxEntry'),
            ('BindOrdered', 'BindOrdered', 'ask s t a p q files', 'ask s t s p q files', 'dxCount'),
        ])

    def test_lexical_application(self):
        # Keep the architecture and even the execution plan synchronized:
        # the language of accepted names must not change underneath it.
        challenge = self.admitted_binder(self.proof_order('BindSpell'), [
            'ArchFlow_bqqLxName_more', 'ArchLaw_dcFrontend', 'dcEmbedded', 'dcLoopStep', 'dcClassification'])
        other = ('BindSpell', 'if n == 255 goto bad', 'if n == 254 goto bad')
        challenge('ArchFlow_bqqLxName_more', other)
        challenge('dcMoreStep', other, ('BindSpellFlow', 'eq in_n (lit bpOctetWord)', 'eq in_n (lit 0xfe)'))
        challenge('dcFrontend', ('BindFrontend', 't q a lex ok', 's q a lex ok'))
        name = ('(Plan_bqqLex_loop V R lit ret eq lt plus sat wrap mul band bor bxor shl shr\n'
                '        quotient rem rb rh rw rd wb wh ww wd\n        (bpCall2 V S p_bqqLxName)')
        self.check_mutations([
            ('BindTokenWrites', 'BindTokensFlow', 'write64 in_out (lit bvSixteen) in_size',
             'write64 in_out (lit bvSixteen) in_kind', 'dcEmitStep'),
            ('BindTokenDispatch', 'BindTokensFlow', 'read8 v_next30', 'read8 in_p', 'dcLoopStep'),
            ('BindTokenReader', 'BindReader', name, name.replace('p_bqqLxName', 'p_bqqLxKind'), 'dcEmbedded'),
        ])

    def test_source_walk(self):
        # Changing both the emitter and its plan must fail on the byte
        # copied by the DFS, not merely on the architecture digest.
        challenge = self.admitted_binder(self.proof_order('BindLibraries'), [
            'ArchFlow_bqqLEmit', 'ArchLaw_baFlatten', 'baAtLevel', 'baAdvance', 'baEmitCopyStep'])
        other = ('BindLibraries', 'c = load8 p\nstore8 out c', 'c = load8 out\nstore8 out c')
        read = 'read8 in_p (lit bvZero) (fun (v_c5 : V) =>'
        challenge('ArchFlow_bqqLEmit_copy', other)
        challenge('baEmitCopyStep', other, ('BindLibrariesFlow', read, read.replace('in_p', 'in_out')))
        challenge('baFlatten', ('BindSourceWalk', 'source src limit s y t call nz',
                                'source tok limit s y t call nz'))
        self.check_mutations([
            ('BindRouteScanning', 'BindRouteScanning', 'foldEdge (last u) r', 'foldEdge u r', 'baScanStep'),
            ('BindRouteBody', 'BindRouteBody', 'readRun y limit free up', 'readRun y limit free slot',
             'baBodyStep'),
        ])

    def test_source_reads(self):
        # The first open must use the submitted path. Re-pin both the code
        # and the flow before requiring the reader proof to reject it.
        challenge = self.admitted_binder(self.proof_order('BindLibraries'), [
            'ArchFlow_bqqClosure', 'ArchFlow_bqqLRead', 'ArchLaw_bqClosure', 'ArchLaw_btSources'])
        other = ('BindLibraries', 'path = name', 'path = out')
        slot = ('BindLibrariesFlow', 'at_bqqLText (lit bvOne) in_name', 'at_bqqLText (lit bvOne) in_out')
        challenge('ArchFlow_bqqClosure', other)
        challenge('bqClosure', other, slot)
        challenge('btReadStep', ('BindLibraries', 'n = call bindRead path buf 131073',
                                 'n = call bindRead buf buf 131073'),
                  ('BindLibrariesFlow', 'use_bindRead in_path in_buf', 'use_bindRead in_buf in_buf'))
        challenge('btSources', ('BindSourceFiles', 'k s t a y q entry moved upper',
                                'k s a t y q entry moved upper'))
        prefix = ('(Plan_bqqLRead V R lit ret eq lt plus sat wrap mul band bor bxor shl shr\n'
                  '        quotient rem rb rh rw rd wb wh ww wd\n        (bpCall3 V S ')
        self.check_mutations([
            ('BindRootReader', 'BindReader', prefix + 'p_bindRead)', prefix + 'p_bfRead)', 'btEmbedded'),
            ('BindRootEntry', *slot, 'btEntryStep'),
            ('BindComplete', 'BindComplete', '(btZero V lit plus sat mul less layout)',
             '(btZero V lit plus plus mul less layout)', 'djProcess'),
        ])

    def test_input_application(self):
        # Follow the same log and spool reads through the combined table.
        # A correct length alone cannot justify a different byte slice.
        challenge = self.admitted_binder(self.proof_order('BindFiles'), [
            'ArchFlow_bfRead_next', 'ArchLaw_brInput', 'ArchLaw_biInputs'])
        wrong = ('BindFiles', 'p = p + n\nroom = room - n', 'p = p + room\nroom = room - n')
        challenge('ArchFlow_bfRead_next', wrong)
        challenge('brRdLoop', wrong, ('BindFetchFlow', 'plus in_p v_n2', 'plus in_p in_room'))
        challenge('biStream', ('BindInputTrace', 'I (plus p n) (sat r n) b', 'I (plus p r) (sat r n) b'))
        challenge('biAccum', ('BindFilePrefix', 'copy j inside', 'copy i inside'))
        challenge('biInputs', ('BindInputProof', 'name ptr cap a v b run nz', 'name cap ptr a v b run nz'))
        prefix = ('(Plan_bindRead_again V R lit ret eq lt plus sat wrap mul band bor bxor shl shr\n'
                  '        quotient rem rb rh rw rd wb wh ww wd\n        call (bpCall3 V S ')
        self.check_mutations([
            ('BindInputReader', 'BindReader', prefix + 'p_bfRead)', prefix + 'p_bindRead)', 'biEmbedded')])
        certify = self.admitted_binder(self.proof_order('BindTyping'), [
            'ArchFlow_bvInfer', 'ArchLaw_bgCompose'])
        certify('bgCompose', ('BindComplete', 'bgPhysical hardware memory reads sources words general',
                              'bgPhysical hardware memory sources sources words general'))

    def test_final_trace(self):
        # The main caller, not just a separately well-typed writer,
        # supplies the cost, sheet and claim operands to the report.
        challenge = self.admitted_binder(self.proof_order('BindMain'), [
            'ArchFlow_bmResult', 'ArchLaw_beLinear', 'ArchLaw_beFormat', 'ArchLaw_boPosition'])
        prices = ('BindMain', 'p = call bindNumber p parts', 'p = call bindNumber p n')
        challenge('ArchFlow_bmResult', prices)
        challenge('beFormat', prices, ('BindPrintFlow', 'use_bindNumber v_p13 v_parts8',
                                      'use_bindNumber v_p13 v_n7'))
        challenge('boPosition', ('BindPositioned', '=> get u a z', '=> get u a a'))
        challenge('beLinear', ('BindConsecutive', 'result u v last', 'result t v last'))
        # Neither the proof image nor the resumed writer may come from
        # the preceding state, even if each supplies a plausible value.
        deliver = self.admitted_binder(self.proof_order('BindFresh'), ['ArchLaw_beDelivered'])
        deliver('beDelivered', ('BindDelivered', 'bgJudged V lit (image u)', 'bgJudged V lit (image t)'))
        deliver('beDelivered', ('BindDelivered', 'n a r h written done', 'n u r h written done'))
        write = self.admitted_binder(self.proof_order('BindFiles'), ['ArchLaw_beWrite'])
        write('beWrite', ('BindSentBytes', 'ih (plus a n) (sat r n)', 'ih (plus a r) (sat r n)'))

    def test_current_lookup(self):
        # Re-pin both the implementation and the derived plan. A stale
        # index, even a matching name, is not a row of this receipt.
        challenge = self.admitted_binder(self.proof_order('BindLabels'), [
            'ArchFlow_bkLookup_loop', 'ArchLaw_bkLabelLaw', 'ArchLaw_bhLive'])
        limit = ('BindLabels', 'if i >= bound goto bad', 'if n >= bound goto bad')
        challenge('ArchFlow_bkLookup_loop', limit)
        challenge('bkLabelLaw', limit, ('BindLookupFlow', 'lt v_i17 v_bound19', 'lt in_n v_bound19'))
        challenge('bhcReport', ('BindLabels', 'store64 p count', 'store64 p stop'),
                  ('BindLookupFlow', 'write64 at_bklBound (lit bvZero) v_count31',
                   'write64 at_bklBound (lit bvZero) in_stop'))
        challenge('bhSelect', ('BindSelection', 'table count layout rows i inside',
                               'table count layout rows n inside'))
        challenge('bhLive', ('BindCurrent', 'count p ref layout rows', 'count ref p layout rows'))

    def test_writer_provenance(self):
        # Shape and type alone do not locate the checked producers. The
        # field must be written by a frame in this run, at the right key.
        challenge = self.admitted_binder(self.proof_order('BindReplay'), [
            'ArchLaw_bhClosed', 'bhTrace', 'bhFilled', 'bhStepRule', 'ArchLaw_bhVisits',
            'ArchLaw_bhChanges', 'ArchLaw_bhWriters'])
        challenge('bhVisits', ('BindVaultVisits', 'provide mid kept tick saved stable',
                               'provide mid kept tick saved valid'))
        # The second set of stores consumes exactly the first post-state.
        # The frame's file, clause and final nonzero word cannot be stale.
        challenge('bhTogether', ('BindVaultMerge', 'w mid t plane next', 'w s t plane next'))
        challenge('bhSecond', ('BindVaultSecond', 'role file table n s v t run live',
                               'role table table n s v t run live'))
        challenge('bhSaves', ('BindVaultSaves', 'step (lit boRightWord) soRoot soClause',
                              'step (lit boRightWord) soRoot soGoal'))
        challenge('bhFilled', ('BindVaultFilled', 'target outcome mt)', 'rule outcome mt)'))
        challenge('bhEndpoint', ('BindVaultStorage', 'agree q held', 'agree p held'))
        challenge('bhStoredRule', ('BindVaultStorage', 'empty off field', 'empty book field'))
        challenge('bhWriterRule', ('BindVaultStorage', 'check book ticket',
                                   'check gate ticket'))
        challenge('bhStepRule', ('BindVaultInduction', 'current name ref found nr',
                                 'current root ref found nr'))
        challenge('bhClosedRule', ('BindVaultUse', 'check book ticket', 'check gate ticket'))
        challenge('bhFilled', ('BindVaultFilled', 'second b mb)', 'first a ma)'))
        challenge('bhSaveLaw', ('BindFinalFlow', 'write64 v_slot1 (lit bvZero) v_ref4',
                                'write64 v_slot1 (lit bvZero) v_d5'))
        challenge = self.admitted_binder(self.proof_order('BindFinal'), ['ArchLaw_bhFlat'])
        challenge('bhFlat', ('BindVaultBank', 'sel (plus p i) x v (s x)', 'sel (plus p p) x v (s x)'))

    def test_writer_filename(self):
        # A successful prefix is insufficient: the endpoint must also
        # contain zero. Re-pin the code and its symbolic plan together.
        challenge = self.admitted_binder(self.proof_order('BindRole'), [
            'ArchLaw_bhFileLaw', 'bhCompareLaw', 'bhPartAdvance', 'bhMatched'])
        challenge('bhCompareLaw', ('BindRole', 'c = load8 q', 'c = load8 p'),
                  ('BindPathFlow', 'read8 v_q0 (lit bvZero)', 'read8 in_p (lit bvZero)'))
        challenge('bhPartAdvance', ('BindRole', 'd = load8 p\nif c != d goto bad',
                                     'd = load8 word\nif c != d goto bad'),
                  ('BindPathFlow', 'read8 in_p (lit bvZero)', 'read8 in_word (lit bvZero)'))

    def test_report_application(self):
        # A prior finish image, or the final history instead of the
        # initial one, cannot justify the resumed writer's receipt.
        challenge = self.admitted_binder(self.proof_order('BindMain'), [
            'ArchLaw_boJoin', 'boAccount', 'BOProvenance'])
        challenge('boJoin', ('BindReportJoin', 'travel s x t reviewed', 'travel s x s reviewed'))
        challenge('boAccount', ('BindReportJoin', 'jobs start stop keep bits',
                                'jobs stop stop keep bits'))
        # Challenge the return image at the judgment and at the resume
        # boundary. Normalizing the whole wrong application can hit fuel.
        challenge('boJoin', ('BindReportJoin', 'typed : bgJudged V lit (image u)',
                             'typed : bgJudged V lit (image t)'))
        challenge('boJoin', ('BindReportJoin', 'work priced u z v ->', 'work priced t z v ->'))
        self.check_mutations([
            ('RecheckCursor', 'BindReportClosed', 'boJoin bfCurrent beDelivered',
             'boJoin bfCurrent (beDelivered Prop)', 'boReport'),
            ('RecheckCursor', 'RecheckCursor', 'bfCurrent boReport',
             'bfCurrent (boReport Prop)', 'endorsedCursor'),
        ])

    def test_single_frame(self):
        # No second success observation: the stored fields and the source
        # replay are projections of one measured frame and the same job.
        challenge = self.admitted_binder(self.proof_order('BindClosed'), [
            'ArchLaw_buViews', 'ArchLaw_buJoined'])
        challenge('buStow', ('BindStowImage', 'request book i p k', 'request book i p p'))
        challenge('buObserve', ('BindEventImage', 'read mid t) run', 'read s t) run'))
        challenge('buViews', ('BindPairedCall', 'one s file log size', 'one s log file size'))
        challenge('buViews', ('BindPairedCall', '(bfParent V s) (bfParent V t) (bytes s)',
                              '(bfParent V s) (bfParent V s) (bytes s)'))
        challenge('buUnify', ('BindUnifiedCall', 'headFree nextFree', 'headFree headFree'))
        self.check_mutations([
            ('BindSessionImage', 'BindSessionImage', 'memo job source table',
             'memo job file table', 'buSession')])

    def test_queue_footprint(self):
        # Even after re-pinning, neither a saved job, a byte observation
        # nor a later ledger state can be replaced by a different one.
        challenge = self.admitted_binder(self.proof_order('BindClosed'), [
            'ArchLaw_duProtect', 'ArchLaw_duGuards', 'ArchLaw_buJoined'])
        challenge('duNode', ('BindWatchNode', 'tag a b old s sel', 'tag b a old s sel'))
        challenge('duEdit', ('BindWatchEdit', 'miss a q x (s a)', 'miss a q x (s q)'))
        challenge('duHistory', ('BindWatchLedger', 's v t plane step live', 's v s plane step live'))
        challenge('duPlane', ('BindWatchReturn', 'read (after p) (s p (BSOne V))',
                              'read (after p) (s p (BSZero V))'))
        challenge('duEvidence', ('BindWatchImage', 'one s file log size', 'one s log file size'))
        challenge('duEvidence', ('BindWatchImage', '(bfParent V s) m select before P',
                                 '(bfParent V s) after select before P'))
        challenge('duLog', ('BindWatchTrack', 'record j n x s t', 'record j n x s s'))

    def test_writer_history(self):
        # The same entry, review and resumed endpoint must drive the
        # nine live references. Each slot edit is an actual parent edit.
        challenge = self.admitted_binder(self.proof_order('BindMain'), [
            'ArchLaw_boRealRoute', 'ArchLaw_boAdmit', 'ArchLaw_boActual'])
        challenge('bfWord', ('BindTouchedWord', 'put q x safe', 'put q p safe'))
        challenge('bfAdmitLaw', ('BindLocalEntry', 'put counter count', 'put head count'))
        challenge('bfRoute', ('BindFrameRoute', 'edit I prior minor', 'edit I seed minor'))
        challenge('boDerive', ('BindTraceRoot', 's t u calls steps', 's t t calls steps'))
        challenge('boActual', ('BindProducers', 'headFree nextFree before', 'headFree headFree before'))
        challenge('boPosition', ('BindPositioned', 's t u origin advance', 's s u origin advance'))

    def test_prior_submissions(self):
        # The queue suffix must end at the entry of this review. The
        # receipt is for the source at submission, not the later state.
        challenge = self.admitted_binder(self.proof_order('BindReview'), [
            'boCut', 'boEntry', 'ArchLaw_boQueued', 'ArchLaw_byBundle'])
        challenge('boCut', ('BindScheduleFold', 'atSubmit u v a b c x', 'atSubmit u v a b b x'))
        challenge('boEntry', ('BindSchedulePrior', 'pay (byAt V S lit rd s) a',
                              'pay (byAt V S lit rd u) a'))
        # The same cut now also feeds the earlier, concrete entry proof.
        challenge('dpPrepare', ('BindSchedule', 'submit reap flush u stop', 'submit reap flush u u'))
        self.check_mutations([('BindSchedulePrior', 'BindSchedule', 'submit reap flush u stop',
                               'submit reap flush u u', 'boEntry')])
        self.check_mutations([('BindPublication', 'BindReady', 'left right paid s earn ok',
                               'left right (BYServed V S lit plus sat rd slots read missing frame buf) s earn ok', 'bgSelf')])

    def test_typed_environment(self):
        # At every global use the referring trial must see the same
        # declaration as a prior source-backed typing derivation.
        challenge = self.admitted_binder(self.proof_order('BindFrames'), [
            'bjChoose', 'bjTransport', 'bjOne', 'ArchLaw_bjCurrent', 'ArchLaw_bvJournal'])
        challenge('bjChoose', ('BindAncestor', 'agree d o alive', 'agree r o held'))
        challenge('bjTransport', ('BindAncestors', 'right t h (J k) v', 'right t h (J k) u'))
        challenge('bjOne', ('BindDependency', 'lift (base d b) cw', 'lift (base d a) cw'))
        challenge('bjSpan', ('BindInduction', 'rows i inside', 'rows j inside'))
        challenge('bvJournal', ('BindJobJudgment', 'meter table n\n            (BXParsed',
                                  'meter table size\n            (BXParsed'))

    def test_allocation_lifetime(self):
        # Check more than the address of a saved proof. It must still be
        # the same live graph with the same types after intervening jobs.
        challenge = self.admitted_binder(self.proof_order('BindNodes'), [
            'ArchLaw_bfLiving', 'bfCount', 'bfAlloc', 'bfFrames', 'bfHistory',
            'bfJudgment', 'bfRecordLaw'])
        counter = ('BindNodes', 'n = n + 1', 'n = n + 0')
        plan = ('BindNodesFlow', 'plus v_n24 (lit bvOne)', 'plus v_n24 (lit bvZero)')
        challenge('bkNodeLaw', counter, plan)
        # Even when the local hit and field proofs track a non-advancing
        # allocator, the separate growth theorem must reject the store.
        challenge('bfCount', counter, plan,
                  ('BindNodesLaw', 'plus v_n24 (lit 0x1)', 'plus v_n24 (lit 0x0)'),
                  ('BindInternLaw', 'plus v_n24 (lit bvOne)', 'plus v_n24 (lit bvZero)'),
                  ('BindInternLaw', 'plus count (lit bvOne)', 'plus count (lit bvZero)'),
                  ('BindInternLaw', 'plus n (lit bvOne)', 'plus n (lit bvZero)'))
        challenge('bfAlloc', ('BindLiveNode', 'tag a b old', 'tag b a old'))
        challenge('bfStore', ('BindLiveBook', '=> f) g h j)', '=> f) g h h)'))
        challenge('bfFrames', ('BindLifeStable', 'bhLast V lit load plus sat mul table n',
                               'bhLast V lit load plus sat mul bound n'))
        challenge('bfHistory', ('BindLifeFold', 'frame suffix (I t)', 'frame suffix (I s)'))
        challenge('bfJudgment', ('BindLiveType', 'same d i hd hi', 'same d d hd hi'))
        challenge('bfRecordLaw', ('BindLifeRetention', 'name ref graph sealed row',
                                  'name root graph sealed row'))
        self.check_mutations([
            ('RecheckCursor', 'BindLifeCurrent', 'bfLiving bhVisits bhChanges bhWriters',
             'bfLiving bhVisits BHTick bhWriters', 'bfCurrent'),
            ('RecheckCursor', 'RecheckCursor', 'bfLiving boJoin bfCurrent',
             'bfLiving boJoin (bfCurrent Prop)', 'endorsedCursor'),
        ])

    def test_unsigned_machine(self):
        # Saturating subtraction only yields the running prefix for a
        # reachable remainder. Check the count, offset, and the actual
        # use of those derived facts in the publication rule.
        files = self.admitted_binder(self.proof_order('BindFiles'), ['ArchLaw_biInputs', 'biStepRest'])
        files('biAccum', ('BindFilePrefix', 'c r n rest small', 'c r r rest small'))
        files('brInput', ('BindReadResult', 'c r n rest small', 'c r r rest small'))
        review = self.admitted_binder(self.proof_order('BindReview'), ['ArchLaw_bnWords', 'bnBounds'])
        review('bnLayout', ('BindIndexModel', 'ms i s)', 'ms i z)'))
        review('bnTranslate', ('BindRegionOrder', 'step q j)', 'step q i)'))
        review('bnResidual', ('BindResidual', 'a c n before little', 'a c a before little'))
        review('bnRanges', ('BindRangeProof', 'now j inside src', 'now i inside src'))
        typing = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose', 'bgPhysical'])
        typing('bgPhysical', ('BindComplete', 'words V lit inc plus sat mul basis',
                              'words V lit inc plus sat sat basis'))

    def test_bit_wiring(self):
        # A single duplicate bit or byte breaks the concrete selector.
        # The encoder must route all eight independent input lanes.
        review = self.admitted_binder(self.proof_order('BindReview'), [
            'ArchLaw_bdHardware', 'bdFinite', 'bdExact', 'bdCode'])
        review('bdAppend', ('BindBitGrid', 'BSNode V V (b (lit bvSeven)) tail',
                            'BSNode V V (b (lit bvSix)) tail'))
        review('bdFinite', ('BindBitGrid', 'bdByte V lit (bit (lit bvSeven)) tail',
                            'bdByte V lit (bit (lit bvSix)) tail'))
        review('bdPack', ('BindBitLane', '(get (lit bvSeven))', '(get (lit bvSix))'))
        typing = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose', 'bgPhysical'])
        typing('bgPhysical', ('BindComplete', 'hardware V lit bit join split wire',
                              'hardware V lit bit join plus wire'))

    def test_frame_implementation(self):
        challenge = self.admitted_binder(self.proof_order('BindFrames'), [
            'ArchFlow_bkFrame', 'ArchLaw_bkFrameLaw', 'ArchLaw_bvChain',
            'ArchLaw_bvFromSource', 'ArchLaw_bvJournal'])
        challenge('bkFrameLaw',
                  ('BindFrames', 'bwSealed data bytes table n', 'bwSealed data bytes table role'),
                  ('BindFramesFlow', 'use_bwSealed at_bkBytes v_bytes5 at_bkTable v_n10',
                   'use_bwSealed at_bkBytes v_bytes5 at_bkTable v_role0'))
        challenge('bkFrameLaw',
                  ('BindFrames', 'bqqRebuild source table n', 'bqqRebuild log table n'),
                  ('BindFramesFlow', 'use_bqqRebuild in_source', 'use_bqqRebuild in_log'))
        challenge('bkFrameLaw',
                  ('BindFrames', 'boRemember role source table n', 'boRemember role log table n'),
                  ('BindFramesFlow', 'use_boRemember v_role0 in_source', 'use_boRemember v_role0 in_log'))
        challenge('brReplay',
                  ('BindFrames', 'bvReplay table n', 'bvReplay table role'),
                  ('BindFramesFlow', 'use_bvReplay in_table in_n', 'use_bvReplay in_table in_role'))

        # The receipt must preserve the spool filename, the successful
        # parser reply and the source that the parent saved in this slot.
        challenge('bvChain', ('BindSession', 'read file buf', 'read source buf'))
        challenge('bvFromSource', ('BindFromSource', 'use bytes n x r nz', 'use bytes n x x nz'))
        challenge('bvFromSource', ('BindFromSource',
            'join entries nz scope', 'join entries nz (bwIndexed V lit load plus sat mul band less meter pool table n layout ord closed)'))
        challenge('bvJournal', ('BindJobJudgment', 'let saved := plus j (lit bySource)',
                                  'let saved := plus j (lit byNeeds)'))

    def test_queue_implementation(self):
        # A correctly counted batch is not evidence that a particular
        # source was checked. Re-pin the implementation AND its plan.
        challenge = self.admitted_binder(self.proof_order('BindJobs'), [
            'ArchFlow_bjIdle_loop', 'ArchLaw_byMachine', 'ArchLaw_byTracked',
            'ArchLaw_buActual', 'ArchLaw_buForward'])
        wrong = ('BindJobs', 'if x == pid goto found', 'if x == x goto found')
        challenge('buReceive', ('BindAccessStep', 'visit j n x s t', 'visit j n n s t'))
        challenge('buDrain', ('BindDrainHeap', 'keep u x w', 'keep u x t'))
        challenge('buDispatch', ('BindDispatchHeap', 'slot j job (wr y b z z) pid',
                                'slot j job (wr y b z z) n'))
        challenge('buPass', ('BindReviewHeap', '(one Memory)', '(one Files)'))
        challenge('buAckLaw', ('BindAfterCall', 'used n x size seen actual good', 'used n m size seen actual good'))
        challenge('byCollect', ('BindChosen', 'serve j released job', 'serve j s job'))
        challenge('ArchFlow_bjLocate_again', wrong)
        challenge('byFindLaw', wrong, ('BindSlotFlow', 'eq v_x3 in_pid', 'eq v_x3 v_x3'))
        challenge('bySaveLaw', ('BindJobs', 'store8 dst c', 'store8 dst 0'),
                  ('BindSlotFlow', 'write8 in_dst (lit bvZero) v_c1', 'write8 in_dst (lit bvZero) (lit bvZero)'))
        challenge('bySendLaw', ('BindJobs', 'bjCopy field required', 'bjCopy field source'),
                  ('BindSlotFlow', 'use_bjCopy v_field12 in_required', 'use_bjCopy v_field12 in_source'))
        challenge('byPrepareLaw', ('BindJobs', 'store64 job pid', 'store64 job 0'),
                  ('BindSlotFlow', 'write64 in_job (lit bvZero) v_pid34', 'write64 in_job (lit bvZero) (lit bvZero)'))
        challenge('byIdleOpen', ('BindJobs', 'if pid != 0 goto bad', 'if pid != pid goto bad'),
                  ('BindSlotFlow', 'eq v_pid3 (lit bvZero)', 'eq v_pid3 v_pid3'))
        self.check_mutations([
            ('BindRetired', 'BindSlotFlow', 'use_bjReceipt v_job9 (lit bvOne)',
             'use_bjReceipt v_pid5 (lit bvOne)', 'byReapLaw'),
            ('BindCollected', 'BindSlotFlow', 'use_bkFrame v_src1 at_bjBuffer',
             'use_bkFrame v_path0 at_bjBuffer', 'byAckLaw'),
            ('BindIndividual', 'BindHistory', 'done (byAt V S lit rd s) a',
             'done (byAt V S lit rd t) a', 'byReceipt'),
            ('BindJobJudgment', 'BindJobJudgment', 'data table saved log size S',
             'data table source log size S', 'bvJournal')])

    def test_resumed_handlers(self):
        # Re-pin a different read at the same address, the failed trial's
        # input in place of its exit, and edits to protected cells.
        check = self.admitted_binder(self.proof_order('BindExports'), [
            'ArchLaw_dmSupply', 'ArchLaw_dmReader', 'ArchLaw_deReplay', 'ArchLaw_dmTrailLaw'])
        check('dmConcrete', ('BindLastActual', 'use ty body node check name fail error line',
                             'use ty ty node check name fail error line'))
        check('dmRelease', ('BindLastActual', 'forward s end walk', 'forward s s walk'))
        check('dmMake', ('BindLastMade', '(writes (lit bvSixteen) (vrRight V lit))',
                         '(writes (lit bvEight) (vrRight V lit))'))
        check('dmRetry', ('BindLastRetried', 'pass d limit m b t', 'pass d limit s b t'))
        check('dmScope', ('BindLastRetried', '(agree old ho (lit bvEight)', '(agree d ho (lit bvEight)'))
        check('dmJudgeLaw', ('BindLastRetried', 'let scoped := scope V lit load final',
                             'let scoped := scope V lit load load'))
        check('dmName', ('BindLastName', 'protect (lit bvEight) (vrLeft V lit)',
                         'protect (lit bvZero) (vrLeft V lit)'))
        check('dmStores', ('BindLastStable', 'step s5 slot z fresh', 'step s5 slot z bump'))
        check('dmStable', ('BindLastStable', 'a b op old', 'a a op old'))
        check('dmByteLaw', ('BindLastPoint', 'real tag c (byte a z)', 'real tag c (byte c z)'))
        check('dmHit', ('BindLastPoint', 'scan V lit plus sat load k count pool z r',
                        'scan V lit plus sat load k count meter z r'))
        self.check_mutations([
            ('BindJoined', 'BindTrialMembers', 'deep kp', 'deep kf', 'bgSpine'),
            ('BindJobCollected', 'BindJobCollected', 'dmReader dePlans bvJournal',
             'dmReader bvZero bvJournal', 'bvCollected')])

    def test_stateful_finish(self):
        # Retain two distinct nonzero proof results. Passing either the
        # wrong argument or an earlier state must fail, even after re-pinning.
        frames = self.admitted_binder(self.proof_order('BindFrames'), [
            'ArchLaw_dePlans', 'ArchLaw_bvJournal'])
        frames('deFinishLaw', ('BindLastFinish', 'ha f a b g', 'ha a a b g'))
        main = self.admitted_binder(self.proof_order('BindMain'), ['ArchLaw_boPosition'])
        exports = self.admitted_binder(self.proof_order('BindExports'), ['ArchLaw_deReplay'])
        exports('deReplay', ('BindLastProof', 'conclusion x y path end', 'conclusion y x path end'))
        exports('deReplay', ('BindLastProof', 'gen engine schema outcome x g path',
                                      'gen engine schema outcome g x path'))
        exports('deReplay', ('BindLastProof', 'shape pair more seal fail error line load',
                                      'shape pair more seal fail line error load'))
        # Check the path actually delivered to the caller, without forcing
        # conversion to expand the entire handler interpreter on mismatch.
        main('boPosition', ('BindPositioned', 'suffix : changes t u', 'suffix : changes t t'))
        main('boPosition', ('BindPositioned', 'suffix : changes t u', 'suffix : changes s u'))

    def test_arena_protection(self):
        # Mutate checked arithmetic, the field being protected, and the
        # log/count match, without changing the type of any operation.
        trial = self.admitted_binder(self.proof_order('BindRedex'), [
            'ArchLaw_faIndex', 'ArchLaw_faFreeze', 'ArchLaw_faSealLaw'])
        trial('faReturn', ('BindArenaReturn',
            'an b (sat p b)', 'an b (sat b p)'))
        trial('faCut', ('BindArenaCut',
            'old w x prefix', 'old n x prefix'))
        trial('faGet', ('BindArenaAddress',
            'first total base p above', 'first total p p above'))
        trial('faLive', ('BindArenaLive',
            'field (fits s) sz se sh', 'field (fits s) sz se se'))
        trial('faFrozen', ('BindArenaFreeze',
            'protect ref href h', 'protect addr href h'))
        trial('faSealLaw', ('BindArenaProof',
            '(nodes u) (slots u) (limit u log size', '(nodes u) (slots u) (limit u table size'))

    def test_frame_layout(self):
        # Check actual address order, slot selection, the count read from the
        # paired run, and both state joins. Repair the pins, not the terms.
        trial = self.admitted_binder(self.proof_order('BindRedex'), [
            'ArchLaw_foBoardLaw', 'ArchLaw_foLimit', 'ArchLaw_foCollectLaw', 'ArchLaw_fnPhysical'])
        trial('foColumns', ('BindRangeColumns',
              'table r cap array j i', 'table r cap array i j'))
        trial('foPool', ('BindRangePool',
              'slots (shr mix (lit bfBucketShift))', 'slots (shr x (lit bfBucketShift))'))
        trial('foSeen', ('BindRangeCount',
              'table s n m notice range', 'table m n m notice range'))
        trial('foBoardLaw', ('BindRangeBoard',
              'single used meter meterGap', 'single bound meter meterGap'))
        trial('foCollect', ('BindRangeCollect',
              'table n t (lit bvZero) b foot watch', 'table n t (lit bvZero) m foot watch'))
        trial('fnPhysical', ('BindInternJob',
              '            log size table n (start u) (counted u) (before u) (after u))',
              '            log size table n (start u) (counted u) (counted u) (after u))'))

    def test_intern_readback(self):
        # Hit or miss: challenge the three post-write reads and move a
        # witness to another exact letter, commit or tape invocation.
        trial = self.admitted_binder(self.proof_order('BindNodes'), ['ArchLaw_fiDecoded'])
        trial('fiTag', ('BindInternReadTag', 'read s fresh z k tag',
              'read s fresh z a tag'))
        trial('fiLeft', ('BindInternReadLeft', 'keep t fresh e slot z fresh',
              'keep t fresh e slot z head'))
        trial('fiRight', ('BindInternReadRight', 'same u fresh h b right',
              'same u fresh h a right'))
        trial('fiClaim', ('BindInternReadClaim', 'move x s st out hit',
              'move v s st out hit'))
        trial('fiLetters', ('BindInternReadLetters', 'step a d b u x m (move a d b',
              'step a d b u x m (move p d b'))
        trial('fiWord', ('BindInternReadWord', 'lift p n z s v t trace',
              'lift p n p s v t trace'))
        trial('fiPost', ('BindInternReadPost', 'word decl u ref w link',
              'word word u ref w link'))
        trial('fiTrail', ('BindInternReadTrail', 'dw k base table j r x u h',
              'dw k base table i r x u h'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_fiChecked'])
        trial('fiGrid', ('BindInternZoneGrid', 'bound (bucket y)',
              'bound (bucket x)'))
        trial('fiExternal', ('BindInternZoneExternal', 'word heads e bins table j z',
              'word heads e bins table i z'))
        trial('fiWithin', ('BindInternZoneWithin', 'extend h wh rh bh',
              'extend h wh rh be'))
        trial('fiInstall', ('BindInternPlaced', 'numbers heads used pool layout',
              'numbers heads pool used layout'))
        trial('fnReady', ('BindInternRow', 'terms frames table n t (lit bvZero) b)\n    (ftClean',
              'terms frames table n t (lit bvZero) m)\n    (ftClean'))

    def test_frame_interner(self):
        # Follow the real collision link, publication slot and each name
        # byte. The second positive control uses the full job interface.
        trial = self.admitted_binder(self.proof_order('BindNodes'), [
            'ArchLaw_fnNodes', 'ArchLaw_fnWords', 'ArchLaw_fnHelpers'])
        trial('fnScan', ('BindInternScan',
              'let link := get s p (lit bvStride)', 'let link := get s p (lit bvEight)'))
        trial('fnEnter', ('BindInternStart',
              'index := fnSlot V lit plus mul shr heads', 'index := fnSlot V lit plus mul shr pool'))
        trial('fnStores', ('BindInternStores',
              'step s5 slot z d hs', 'step s5 slot z head hs'))
        trial('fnLetter', ('BindInternLetter',
              '(byte u a z)', '(byte u b z)'))
        trial('fnWordKeep', ('BindInternAcross',
              'table rows u m t (step', 'table rows u u t (step'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_fnPhysical'])
        trial('fnReady', ('BindInternRow',
              'sat byte table n heap safe', 'sat byte table stop heap safe'))
        trial('fnPhysical', ('BindInternJob',
              'links bound shr buckets meter pool (bmWriteOne', 'links bound shr buckets pool meter (bmWriteOne'))
        trial('fnPhysical', ('BindInternJob',
              '(counted u) x (before u) (after u) basis', '(counted u) x (after u) (after u) basis'))

    def test_frame_memory(self):
        # Different starting addresses do not imply disjoint words.
        # The concrete BMSeparate proof covers every pair of lanes.
        trial = self.admitted_binder(self.proof_order('BindReceipts'), [
            'ArchLaw_fmBus', 'ArchLaw_fmPhysical'])
        trial('fmNotice', ('BindByteArea', 'BMSeparate V lit plus write read', 'BCDiff V read write'))
        trial('bmWrites', ('BindByteBus', 's (plus a o) (split x)', 's (plus a o) (split o)'))
        trial('fmNotice', ('BindByteNames', 'select s p i x q o', 'select s p i x q i'))
        trial('fmPacket', ('BindBytePacket', 'let addr := plus q o', 'let addr := plus q q'))
        trial('fmReport', ('BindByteReport', 'payload := split x', 'payload := split p'))
        trial('fmPhysical', ('BindByteJob',
              '(plus log size) (counted u) x (before u) (after u))',
              '(plus log size) (counted u) x (after u) (after u))'))
        proof = 'fmReady V (V -> V) terms frames lit plus sat mul less load byte half word store'
        trial('fmPhysical', ('BindByteJob', proof, proof.replace('half word', 'word half')))

    def test_universe_binding(self):
        # Reject the wrong native bit, the proof for another field or
        # an unrelated provider at the actual journal and payment.
        trial = self.admitted_binder(self.proof_order('BindPublish'), ['ArchLaw_fuPhysical'])
        trial('fuDecode', ('BindUniverseBits', 'spot fuBitOne bvZero bvTwo',
              'spot fuBitZero bvZero bvTwo'))
        trial('fuDecode', ('BindUniverseBits', 'same bvSeven bvEight equal',
              'same bvEight bvSeven equal'))
        trial('fuAbove', ('BindUniverseBits', 'step i (prior I start step) nz',
              'step z (prior I start step) nz'))
        trial('fuReceipt', ('BindUniversePacked', 'decode V lit inc plus sat mul laws tags',
              'decode V lit inc plus sat sat laws tags'))
        trial('fuBill', ('BindUniversePayment', 'let all := checked digits',
              'let all := checked laws'))
        trial = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose'])
        trial('bgDeliver', ('BindCertificate', 'policy V lit (image u) plus sat mul less',
              'policy V lit (image u) plus mul sat less'))
        trial('bgCompose', ('BindComplete', 'bgGeneral grants journal policy',
              'bgGeneral grants journal hit'))
        trial = self.admitted_binder(self.proof_order('BindExports'), ['ArchLaw_dmReader'])
        trial('dmReader', ('BindLastReader', '(dmHit dmScan) policy',
              '(dmHit dmScan) steps'))
        self.check_mutations([
            ('BindJobCollected', 'BindJobCollected', 'bvJournal drAccess fuEntry',
             'bvJournal drAccess fuTyped', 'bvCollected')])

    def test_universe_model(self):
        # This proof consumes the actual admission judgment and publication
        # receipt. Even a re-pinned calculus allowing a self-typed sort must
        # fail model construction, independently of executable test inputs.
        trial = self.admitted_binder(self.proof_order('BindPublish'), [
            'ArchLaw_fuModel', 'ArchLaw_fuTyped', 'ArchLaw_fuEntry', 'ArchLaw_fuPayment'])
        trial('fuAtomicSortNode', ('BindCalculus', '(plus (m t (lit bvEight)) (lit bvOne)) k0 v',
              '(m t (lit bvEight)) k0 v'))
        trial('fuFormationRules', ('BindUniverseModel', '(plus (fuLevel V lit m x) (lit bvOne))',
              '(fuLevel V lit m x)'))
        trial('fuAtomicSortNode', ('BindUniverseAtomic', 'give head level',
              'give head tail'))
        trial('fuCompareRules', ('BindUniverseCompare', 'V lit m x y u v)',
              'V lit m x y u u)'))
        trial('fuClose', ('BindUniverseAlgebra', 'h44 h45 h46',
              'h44 h46 h45'))
        trial('fuLevelsLaw', ('BindUniverseLevels', '(ok result head)',
              '(ok head result)'))
        trial('fuLevelsLaw', ('BindUniverseLevels', '(prop thm d78)',
              '(prop thm d10)'))
        trial('fuAdvanceLaw', ('BindUniverseAdvance', '(step i z)',
              '(step z z)'))
        trial('fuStrictLaw', ('BindUniverseStrict', '(different (level body))',
              '(different (level ty))'))
        trial('fuRebase', ('BindUniverseRebase', 'row x ty body',
              'row x ty ty'))
        trial('fuAdmit', ('BindUniverseEntry', 'get witness digits b',
              'get ty digits b'))
        trial('fuBill', ('BindUniverseReceipt', 'row (sat n (lit bvOne))',
              'row n'))
        trial('fuBill', ('BindUniversePayment', 'takeAll info all',
              'takeAll info (fun (k : V) (hk : less k n) => all n hk)'))
        trial('fuBill', ('BindUniversePayment', 'nonempty (row i) (all i)',
              'nonempty (row n) (all n)'))

    def test_sector_layout(self):
        # Compact local declarations leave room for a larger window
        # below the same 128 KiB source limit. Pin the emitter and scanner independently.
        scan = self.admitted_binder(self.proof_order('BindCover'), ['ArchFlow_bphScan_next'])
        scan('ArchFlow_bphScan_next',
             ('BindCover', 'n >= 182 goto done', 'n >= 183 goto done'))
        scan('ArchFlow_bphScan_next',
             ('BindCover', 'width > 2528 goto done', 'width > 2529 goto done'))
        emit = self.admitted_binder(self.proof_order('BindSlice'),
                                    ['ArchFlow_bindSlice', 'ArchFlow_bindSlice_again',
                                     'ArchFlow_bslcRef'])
        emit('ArchFlow_bindSlice',
             ('BindSlice', 'count > 182 goto bad', 'count > 183 goto bad'))
        emit('ArchFlow_bindSlice_again',
             ('BindSlice', 'total > 2528 goto bad', 'total > 2529 goto bad'))
        emit('ArchFlow_bslcRef',
             ('BindSlice', 'p = call bgChar p 99', 'p = call bgChar p 98'))

    def test_batch_geometry(self):
        # The array bounds are part of each pinned implementation. The
        # argument table has a leading word, the two row tables a zero row.
        for module, name, size in (
                ('BindArguments', 'bkaData', 8 + 10 * 320 * 8),
                ('BindArguments', 'bkaPairs', 161 * 16),
                ('BindExports', 'bkeRanges', 162 * 16),
                ('BindPorts', 'bptTable', 13 * 320 * 24),
                ('BindCover', 'bphSectors', 321 * 48),
                ('BindLenses', 'bvtPanels', 321 * 16),
                ('BindReceipts', 'bxSource', 1048576)):
            source = (CHECK.parent / (module + '.form')).read_text().splitlines()
            self.assertIn(f'space {name} {size}', source)
        self.assertLessEqual(900000 + 321 * 16 + (1 + 2 * 320) * 8, 1048576)
        port = self.admitted_binder(self.proof_order('BindPorts'),
                                    ['ArchFlow_bptSlot', 'bbSlot', 'bbScratch'])
        port('bbSlot', ('BindPorts', 'n = n * 320', 'n = n * 319'),
             ('BindPortsFlow', 'mul v_n4 (lit 0x140)', 'mul v_n4 (lit 0x13f)'))
        # Two odd classes require 161 groups for 320 panels.
        join = self.admitted_binder(self.proof_order('BindJoin'), ['ArchFlow_bindJoin'])
        join('ArchFlow_bindJoin', ('BindJoin', 'total > 161', 'total > 162'))
        seq = self.admitted_binder(self.proof_order('BindSequence'),
                                   ['ArchFlow_bsqIndex', 'ArchFlow_bsqIndex_next'])
        seq('ArchFlow_bsqIndex', ('BindSequence', 'vec = tab + 5136', 'vec = tab + 5135'))
        seq('ArchFlow_bsqIndex_next',
            ('BindSequence', 'if a != needed goto bad', 'if a < needed goto bad'))

    def test_cell_spelling(self):
        # Marks still state the literal bytes. Even abbreviations not
        # selected for this particular image have to be exact.
        self.check_mutations([
            ('BoundRows', 'BoundRows', 'def W : XByte := b10', 'def W : XByte := b11', 'bpSpelling'),
            ('BoundRows', 'BoundRows', 'def a : XByte := b15', 'def a : XByte := b75', 'bpSpelling'),
            ('BoundRows', 'BoundRows', 'def j : XByte := bd8', 'def j : XByte := bd0', 'bpSpelling'),
            *[('BoundRows', 'BoundRows', f'def {symbol} : XByte := b{byte}',
               f'def {symbol} : XByte := b00', 'bpSpelling')
              for symbol, byte in zip('klmnopqrs', '17 14 fe fb 55 ec 83 02 09'.split(), strict=True)],
            ('RecheckQuotas', 'RecheckQuotas', 'bpvBook bAppend bpSpelling',
             'bpvBook bAppend bAppend', 'endorsedQuotas'),
        ])

    def test_panel_publication(self):
        trial = self.admitted_binder(self.proof_order('BindPublish'),
                                     ['ArchLaw_bpBound', 'ArchLaw_bpFrontier',
                                      'ArchFlow_bpBoundary', 'ArchFlow_bpRow', 'ArchFlow_bpRow_normal',
                                      'ArchFlow_bpPack_loop'])
        trial('ArchFlow_bpPack_loop', ('BindPublish', 'store16 q 0x6120', 'store16 q 0x6220'))
        trial('ArchFlow_bpPack_loop', ('BindPublish', 'word != 0x38646220', 'word != 0x30646220'))
        # Both ends of the extra one-byte spellings, including the common
        # advance. Check the input token as well as the emitted identifier.
        for old, new in [('word != 0x37316220', 'word != 0x36316220'),
                         ('store16 q 0x6b20', 'store16 q 0x6c20'),
                         ('word != 0x39306220', 'word != 0x38306220'),
                         ('store16 q 0x7320', 'store16 q 0x7220'),
                         ('shortByte:\nq = q + 2', 'shortByte:\nq = q + 3')]:
            trial('ArchFlow_bpPack_loop', ('BindPublish', old, new))
        # Keep every earlier hint and the next later hint as a control; size excludes the first row.
        for hint in (99, 123, 127, 131, 140, 142):
            trial('ArchFlow_bpRow', ('BindPublish', 'if size < 141 goto normal',
                                    f'if size < {hint} goto normal'))
        # The old first-plain cut no longer fits the combined PTY image.
        trial('ArchFlow_bpRow', ('BindPublish', 'if size >= 121 goto flush',
                                'if size >= 54 goto flush'))
        trial('ArchFlow_bpRow', ('BindPublish', 'if size >= 143 goto flush',
                                'if size >= 144 goto flush'))
        # The former plain split needed 257 sectors on the PID 1 image.
        # Keep both the old charged cuts and a larger, riskier cut as controls.
        trial('ArchFlow_bpRow_normal', ('BindPublish', 'size <= 122880 goto write',
                                       'size <= 125200 goto write'))
        for cut in (102400, 103800, 108544):
            trial('ArchFlow_bpRow_normal', ('BindPublish', 'size > 107520 goto flush',
                                           f'size > {cut} goto flush'))

        def change(old, new, plan, replacement):
            trial('bpBound', ('BindPublish', old, new), ('BindPanelFlow', plan, replacement))

        change('if part > 320 goto bad', 'if part > 321 goto bad',
               'lt (lit 0x140) (plus part5', 'lt (lit 0x141) (plus part5')
        for tag, length, reply, after in (
                ('bpMarks', 'size9 bpIndex', 'ok15', 'base = addr bpPart'),
                ('bpRows', 'out2 bpPart', 'ok22', 'name = addr bpCells'),
                ('bpName', 'out28 bpPart', 'ok35', 'base = addr bpEnds')):
            src = 'if size > 131072 goto bad\nname = addr ' + tag
            plan = 'lt (lit 0x20000) (sat ' + length
            change(src, src.replace('131072', '131073'), plan, plan.replace('20000', '20001'))
            src = 'if ok == 0 goto bad\n' + after
            plan = 'eq ' + reply + ' (lit 0x0)'
            change(src, src.replace('== 0', '== 1'), plan, plan.replace('0x0', '0x1'))

        # Exercise the charged rank, the authorized panel lookup, and
        # the advisory cut. Repinning a matching unsafe plan as well
        # must still leave the independently imported frontier proof.
        for old, new in (
                ('n = index - plain', 'n = index - priced'),
                ('if n > priced goto bad', 'if n < priced goto bad'),
                ('slot = call bphPart n', 'slot = call bphPart last'),
                ('if slot == 0 goto bad', 'if slot == 1 goto bad'),
                ('off = slot * 8', 'off = slot * 4'),
                ('if stop != n goto good', 'if stop == n goto good')):
            trial('ArchFlow_bpBoundary', ('BindPublish', old, new))
        trial('ArchFlow_bpRow', ('BindPublish', 'if last == out goto flush',
                                'if last != out goto flush'))
        for old, new, plan, replacement in (
                ('if slot > 320 goto bad', 'if slot > 321 goto bad',
                 'lt (lit 0x140) part bad', 'lt (lit 0x141) part bad'),
                ('if stop != n goto good', 'if stop != last goto good',
                 'eq stop n (write64 border', 'eq stop last (write64 border'),
                ('store64 ptr last\ngood:', 'store64 ptr n\ngood:',
                 'border (lit 0x0) last good', 'border (lit 0x0) n good')):
            trial('bpFrontier', ('BindPublish', old, new),
                  ('BindPublishFlow', plan, replacement))

    def test_annotation_path(self):
        # Formation must supply one starting type and a path of common
        # Steps to the very same tag-zero sort, even on a definition.
        trial = self.admitted_binder(self.proof_order('BindPublish'), [
            'ArchLaw_fsRules', 'ArchLaw_fsTrace', 'ArchLaw_fsFixedLaw'])
        trial('fsStops', ('BindCommonStop', 'extend t u edge', 'extend t v edge'))
        trial('fsStops', ('BindCommonStop', 'here t k tag', 'here t t tag'))
        trial('fsRecord', ('BindCommonRecord', 'use u (form t', 'use v (form t'))
        trial('fsErase', ('BindCommonErase', 'sort b e y sy', 'sort b c y sy'))
        trial('fsErase', ('BindCommonErase', 'head y (lit bvFour) p hp',
              'head y (lit bvFour) d hp'))
        trial('fsDecorate', ('BindCommonDecorate', 'erase V lit m plus w k',
              'erase V lit m sat w k'))
        trial('fsTieShift', ('BindCommonTieShift', 'ee t c n s u h', 'ee t c c s u h'))
        trial('fsTieSubstitute', ('BindCommonTieSubstitute', 'rb t c n s x y u',
              'rb t c n s y x u'))
        trial('fsTieExpose', ('BindCommonTieExpose', 'sb t u i j y', 'sb t t i j y'))
        trial('fsTieTyping', ('BindCommonTieTyping', 'apply t c f x y p d v',
              'apply t c f f y p d v'))
        trial('fsProject', ('BindCommonProject', 'w R S b r6 r7 r8 r9',
              'w R S b r6 r7 r9 r8'))
        trial('fsProject', ('BindCommonPath', 'S x y', 'S y x'))
        trial('fsInvert', ('BindCommonInvert', 'x y move', 'y x move'))
        trial('fsInvert', ('BindCommonInvert', 'use a tag kind', 'use s tag kind'))
        trial('fsCopy', ('BindCommonDetail', 'typed ty z v', 'typed ty z u'))
        trial('fsUniform', ('BindCommonUniform', 'invert V lit m plus sat less ty s a',
              'invert V lit m plus sat less body s a'))
        trial('fsUniform', ('BindCommonDetail', 'm s z', 'm ty z'))
        trial('fsUniform', ('BindCommonDetail', 'fsEdge V lit m plus sat less) v s',
              'fsEdge V lit m plus sat less) s v'))

    def test_common_judgments(self):
        # Close each group of calculus rules under the same intersection.
        # Fix the two witness values before choosing a target interpretation.
        trial = self.admitted_binder(self.proof_order('BindPublish'), [
            'ArchLaw_fsModel', 'ArchLaw_fsFixedLaw'])
        trial('fsLiftShift', ('BindCommonShift', 'e t c n s u p q r x y',
              'e t c c s u p q r x y'))
        trial('fsLiftSubstitute', ('BindCommonSubstitute', 't c n s x y u p (a w h)',
              't c n s y x u p (a w h)'))
        trial('fsLiftExpose', ('BindCommonExpose', 't k u v (s w h)',
              't k v v (s w h)'))
        trial('fsLiftSyntaxRules', ('BindCommonSyntaxRules', 'g x y eq (ev w h)',
              'g x x eq (ev w h)'))
        trial('fsLiftEffect', ('BindCommonEffect', 'f x v p q)',
              'f f v p q)'))
        trial('fsLiftEvaluate', ('BindCommonEvaluate', 'a t e f x v p',
              'a t e x f v p'))
        trial('fsLiftReduce', ('BindCommonReduce', 't p u ha (hb w h)',
              't t u ha (hb w h)'))
        trial('fsLiftCompare', ('BindCommonCompare', 'ra x y l a b',
              'ra x y l b a'))
        trial('fsLiftConvert', ('BindCommonConvert', 'rf x y a b (i w h)',
              'rf x y b a (i w h)'))
        trial('fsLiftFormation', ('BindCommonFormation', 't c u v (a w h)',
              't c v v (a w h)'))
        trial('fsLiftTyping', ('BindCommonTyping', 't c f x y p d v q0',
              't c x f y p d v q0'))
        trial('fsShow', ('BindCommonView', 'fromMaximumLeft fromMaximumRight',
              'fromMaximumRight fromMaximumLeft'))
        trial('fsJoin', ('BindCommonJoin', 'joinTyping V lit m plus sat less',
              'joinTyping V lit m sat plus less'))
        trial('fsCopy', ('BindCommonCopy', 'done (form w valid) (infer w valid)',
              'done (infer w valid) (form w valid)'))
        trial('fsCopy', ('BindCommonDetail', 'typed body z u -> conv u ty',
              'typed body z u -> conv ty u'))
        trial('fsUniform', ('BindCommonUniform', 'give s u v (copy',
              'give u s v (copy'))
        trial('fsUniform', ('BindCommonUniform', 'copy V lit m plus sat less ty body',
              'copy V lit m plus sat less body ty'))
        trial('fsFixedLaw', ('BindCommonProof', 'fsUniform fsModel fsCopy',
              'fsUniform fsModel fsModel'))
        # The first closed operand of bgCompose supplies the uniform proof.
        trial = self.admitted_binder(self.proof_order('BindReview'), ['ArchLaw_byBundle'])
        trial('byBundle', ('BindPublication', 'dpJourney uniform',
              'dpJourney (fun (V : Type1) (lit : W64 -> V) (m plus sat : V -> V -> V) => '
              'uniform V lit m sat plus)'))
        self.check_mutations([
            ('BindCommonGate', 'BindCommonGate', 'byBundle fsFixedLaw',
             'byBundle fsModel', 'byChecks'),
        ])
        # Consume that very proof in the paid job, on the written operands.
        trial = self.admitted_binder(self.proof_order('BindTyping'), [
            'ArchLaw_fwAll', 'ArchLaw_bgCompose'])
        trial('fwRows', ('BindWrittenRows', 'uniform V lit m plus sat less k ty body',
              'uniform V lit m plus sat less k body ty'))
        trial('fwRows', ('BindWrittenSource', 'fsFixed V lit m plus sat less k ty body',
              'fsFixed V lit m plus sat less k ty ty'))
        trial('bgDeliver', ('BindCertificate', 'fwAll uniform V S lit (image u) plus sat mul band',
              'fwAll uniform V S lit (image u) sat plus mul band'))
        trial('bgCompose', ('BindComplete', 'bgGeneral grants journal policy uniform',
              'bgGeneral grants journal uniform policy'))

    def test_written_dependencies(self):
        # Preserve the token but rebuild the sort and conversion evidence
        # in the very trial used for the recursive scope judgment.
        trial = self.admitted_binder(self.proof_order('BindTyping'), [
            'ArchLaw_fwAll', 'ArchLaw_bgCompose'])
        trial('fwRestore', ('BindWrittenRestore', 'token a b c ->',
              'token a b b ->'))
        trial('fwResume', ('BindWrittenResume', 'lit base d k ty body token',
              'lit base r k ty body token'))
        trial('fwResume', ('BindWrittenResume', 'realized V lit trial plus',
              'realized V lit m plus'))
        trial('fwResume', ('BindWrittenResume', 'uniform V lit trial plus',
              'uniform V lit base plus'))
        trial('fwDescend', ('BindWrittenDescend', 'each i bound',
              'each n bound'))
        trial('fwDescend', ('BindWrittenDescend', 'trial k ty witness ext node',
              'trial k ty ty ext node'))
        trial('fwDescend', ('BindWrittenDescend', '(token i) r trial',
              '(token i) r base'))
        trial('fwDescend', ('BindWrittenDescend', 'source jt jw valid',
              'source jw jt valid'))
        trial('fwDescend', ('BindWrittenDescend', 'trial plus less live linked z',
              'base plus less live linked z'))
        trial('fwDescend', ('BindWrittenSource', 'trial plus mul less live table i D',
              'trial plus mul less live table n D'))
        trial('fwDescend', ('BindWrittenSource', 'trial plus sat less (token i) k ty witness',
              'base plus sat less (token i) k ty witness'))
        trial('fwDescend', ('BindWrittenSource', 'BVNode V lit base k ty witness d',
              'BVNode V lit base k ty witness r'))
        trial('fwRows', ('BindWrittenRows', 'src token library each',
              'src token library library'))
        trial('bgDeliver', ('BindCertificate', 'table n rows subject library',
              'table n rows subject subject'))

    def test_written_typing(self):
        # Keep one slot, its written body, and the actual checking trial.
        # Other trials have to retain this same reference and payload.
        trial = self.admitted_binder(self.proof_order('BindTyping'), [
            'ArchLaw_fwAll', 'ArchLaw_bgCompose'])
        trial('fwRealize', ('BindWrittenMeaning', 'convert body u ty witness',
              'convert ty u ty witness'))
        trial('fwRealize', ('BindWrittenMeaning', 'convert body u ty witness eq',
              'convert body u body witness eq'))
        trial('fwIndex', ('BindWrittenName', 'bvSym V val body eb',
              'bvSym V val ty eb'))
        trial('fwOther', ('BindWrittenShared', 'keep r h refLive',
              'keep r e refLive'))
        trial('fwOther', ('BindWrittenShared', 'keep d h declLive',
              'keep d e declLive'))
        trial('fwRows', ('BindWrittenRows', 'subjects i bound',
              'subjects n bound'))
        trial('fwRows', ('BindWrittenRows', 'load d k ty body (view',
              'load r k ty body (view'))
        trial('fwRows', ('BindWrittenRows', 'realize V lit m plus sat less k ty body checked',
              'realize V lit m plus sat less k body ty checked'))
        trial('fwRows', ('BindWrittenSource', '(load d (lit bvEight)) (load d (lit bvSixteen))',
              '(load d (lit bvEight)) (load d (lit bvEight))'))
        trial('fwRealize', ('BindWritten', 'typed body z ty ->',
              'typed body z body ->'))
        trial('bgDeliver', ('BindCertificate', 'cur table n rows subject',
              'cur table v rows subject'))
        trial('bgDeliver', ('BindInvoice', 'cell credit cur table n ->',
              'cell credit cur table v ->'))
        # Even with the right number of rows, the token cursor and the
        # declaration table cannot be replaced by the source or tape base.
        trial('bgDeliver', ('BindCertificate', 'cell credit cur table n rows subject library',
              'cell credit src table n rows subject library'))
        trial('bgDeliver', ('BindInvoice', 'cell credit cur table n ->',
              'cell credit cur data n ->'))

    def test_body_typing(self):
        # The checked body inhabits a type convertible to the submitted
        # annotation. All judgments use one closed interpretation in the
        # trial that saw those exact payload fields.
        trial = self.admitted_binder(self.proof_order('BindTyping'), [
            'ArchLaw_fvExpose', 'ArchLaw_ffFocusLaw', 'ArchLaw_bgCompose'])
        trial('fvForce', ('BindVerdictOrigin', 'V x (lit bvEight)) tag',
              'V x (lit bvEight)) seven'))
        trial('fvDefinition', ('BindVerdictDef', 'accept s u hs hu',
              'accept u u hs hu'))
        trial('fvTheorem', ('BindVerdictProp', 'onThm tag hp',
              'onThm tag tag'))
        trial('fvFields', ('BindVerdictFields', 'judge k x b',
              'judge k x a'))
        trial('fvExpose', ('BindVerdictProof', 'k ty body d node',
              'k body ty d node'))
        trial('fvExpose', ('BindVerdictProof', 'valid Convertible SortOf HasType rules',
              'valid Convertible HasType SortOf rules'))
        trial('ffFocusLaw', ('BindFinalChosen', 'k ty value d node valid',
              'k ty ty d node valid'))
        trial('fvDefinition', ('BindVerdict', 'typeOf body z u',
              'typeOf ty z u'))
        trial('fvDefinition', ('BindVerdict', 'conv u ty',
              'conv u body'))
        trial('fvDefinition', ('BindVerdict', 'm s e) z) -> P',
              'm u e) z) -> P'))
        trial = self.admitted_binder(self.proof_order('BindFrames'), [
            'ArchLaw_bjCurrent', 'ArchLaw_bvJournal'])
        trial('bjOne', ('BindDependency', 'k ty witness d node valid',
              'k witness witness d node valid'))
        trial = self.admitted_binder(self.proof_order('BindReplay'), [
            'ArchLaw_bvSound', 'boBuild', 'boFirst'])
        trial('boBuild', ('BindJoinRule', 'g proof decl stable root ed',
              'g part decl stable root ed'))
        trial('boFirst', ('BindFirstBody', 'root valid typed',
              'root valid valid'))
        trial('bvSound', ('BindCalculus', 'claim Convertible SortOf HasType',
              'claim Convertible SortOf SortOf'))

    def test_paid_subject(self):
        # The exact lexical tag and trial image must belong to the row
        # dispatched by this job, not to a second parse or a log size.
        trial = self.admitted_binder(self.proof_order('BindFrames'), [
            'ArchLaw_bvFromSource', 'ArchLaw_bvJournal'])
        trial('dxCount', ('BindOrdered', 'ask s u p slot tag idx body',
              'ask s s p slot tag idx body'))
        trial('dxCount', ('BindOrdered', 'ask s u p slot tag idx body',
              'ask s u i slot tag idx body'))
        trial('bxRecorded', ('BindFromSource', 'give k ty value tag operands proof lexed',
              'give k ty value tag operands proof operands'))
        trial = self.admitted_binder(self.proof_order('BindTyping'), [
            'ArchLaw_ffLast', 'ArchLaw_ffView', 'ArchLaw_ffFocusLaw', 'ArchLaw_bgCompose'])
        trial('ffLast', ('BindFinalNumber', '(zero i)',
              '(zero z)'))
        trial('ffView', ('BindFinalFields', 'ty) left',
              'ty) right'))
        trial('ffFocusLaw', ('BindFinalChosen', 'library D admit i bound',
              'library D admit n bound'))
        trial('ffFocusLaw', ('BindFinalChosen', 'rows i bound',
              'rows n bound'))
        trial('ffFocusLaw', ('BindFinalChosen', 'd m k ty value ext node',
              'd m k value ty ext node'))
        trial('bgDeliver', ('BindCertificate', 'offer n positive',
              'offer size nonempty'))
        trial('bgPhysical', ('BindComplete', 'ffLast V lit inc plus sat mul basis',
              'ffLast V lit inc plus sat plus basis'))
        trial('bgDeliver', ('BindInvoice', 'cur table n) -> P',
              'cur table r) -> P'))

    def test_paid_dispatch(self):
        # The observed decision must yield the dispatch of this role,
        # table and actual last reference, with the same result.
        trial = self.admitted_binder(self.proof_order('BindFrames'), [
            'ArchLaw_fpChoose', 'ArchLaw_bvJournal'])
        trial('fpPick', ('BindChoiceSelect', 'role table n v trial',
              'role table n n trial'))
        trial('buSession', ('BindSessionImage', 'via job a decided',
              'via job saved decided'))
        trial('bvJournal', ('BindJobJudgment', '(ex u) (rt u) job table n reply',
              '(ex u) (ex u) job table n reply'))
        trial = self.admitted_binder(self.proof_order('BindRoots'), [
            'ArchFlow_bkRoots', 'ArchLaw_fpLinked'])
        trial('fpExportLaw', ('BindChoiceExports', 'unpack one m x',
              'unpack width m x'))
        trial('fpRootsLaw', ('BindChoiceRoots', 'consume final audited physical goal last',
              'consume final audited installed goal last'))
        trial('fpPairLaw', ('BindChoicePairs', '(batch g) j v t r',
              '(batch g) i v t r'))
        trial('fpWire', ('BindChoiceLink', 'give (start ex rt)',
              'give (start rt ex)'))
        trial('fpExportLaw', ('BindPostedFlow', 'to_pairs in_last (lit bvOne)',
              'to_pairs in_last in_role'))
        trial('fpPairLaw', ('BindPostedFlow', 'eq v_ref15 in_last',
              'eq v_ref15 v_ref13'))
        trial('fpRootsLaw', ('BindRoots', 'bkgTake p root last', 'bkgTake p root p'),
              ('BindRootsFlow', 'use_bkgTake at_bkgPaid at_bkgLinked in_last',
               'use_bkgTake at_bkgPaid at_bkgLinked at_bkgPaid'))
        trial('fpRootsLaw', ('BindRoots', 'bkgConsumer p root fn result last',
              'bkgConsumer p root root result last'),
              ('BindRootsFlow', 'in_p in_root in_fn in_result in_last (fun',
               'in_p in_root in_root in_result in_last (fun'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_fjInstall'])
        trial('fjInstall', ('BindFrameInstall', 'link V (V -> V) Q lit plus',
              'link V (V -> V) V lit plus'))

    def test_paid_log(self):
        # Do not substitute a different log for the frame's own job.
        trial = self.admitted_binder(self.proof_order('BindFiles'), [
            'ArchLaw_fhJournalLaw', 'ArchLaw_fhGeneralLaw'])
        trial('fhJournalLaw', ('BindSpoolLog', 'len (end u) observed nz',
              'len (start u) observed nz'))
        trial('fhGeneralLaw', ('BindSpoolOrdinary', 'every r loaded f f response',
              'every r r f f response'))
        trial = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose'])
        trial('fhServicesLaw', ('BindSpoolCharges', 'io step start end results',
              'io step start start results'))
        trial('fhServicesLaw', ('BindSpoolCharges', 'every call done (biLog V S Q step start end)',
              'every call done (biLog V S Q step end start)'))
        trial('bgDeliver', ('BindCertificate', 'record (plus j (lit bvEight))',
              'record (plus j (lit bySource))'))
        trial('bgDeliver', ('BindCertificate', 'log (lit byLogCap) u size fetched nonempty',
              'log (lit bvProofBuffer) u size fetched nonempty'))
        trial('bgPhysical', ('BindComplete', 'getLog noted missing record log stable',
              'getLog getLog missing record log stable'))

    def test_paid_input(self):
        # A separately verified reader is not enough. Its returned size,
        # actual post-read heap and byte interval belong to THIS job.
        trial = self.admitted_binder(self.proof_order('BindFiles'), ['ArchLaw_fhLoaded', 'ArchLaw_fhAt'])
        trial('fhAt', ('BindSpoolSelectors', '(copied u) reply nz',
              '(made u) reply nz'))
        trial('fhLoaded', ('BindSpoolLoad', 'results u file buf cap s v t',
              'results u file buf buf s v t'))
        trial('fhLoaded', ('BindSpoolLoad', 'results u file buf cap s v t',
              'results u file buf cap t v s'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_fjInstall'])
        trial('fjInstall', ('BindFrameInstall', 'fhAt V (V -> V) Q lit made copied',
              'fhAt V (V -> V) Q lit made made'))
        trial = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose'])
        trial('fhServicesLaw', ('BindSpoolCharges', 'accept call done fetch',
              'accept call call fetch'))
        trial('frSession', ('BindReportSession', 'respond file buf (lit bvProofBuffer) bytes got nz',
              'respond file buf (lit bvProofBuffer) size got nz'))
        trial('frSession', ('BindReportSession', 'respond file buf (lit bvProofBuffer)',
              'respond file table (lit bvProofBuffer)'))
        trial('bgDeliver', ('BindCertificate', '(loaded u) (respond u) (entered u)',
              '(read u) (respond u) (entered u)'))
        trial('bgPhysical', ('BindComplete', 'takeFile loaded count (erase io)',
              'takeFile takeFile count (erase io)'))

    def test_spool_entry(self):
        # The role probe and file-name interpreter must start on the
        # incoming heap. The read must use the resulting image and the
        # same file that is unlinked before label scanning.
        trial = self.admitted_binder(self.proof_order('BindRole'), [
            'ArchLaw_fhValidated', 'ArchLaw_fhWrittenLaw'])
        trial('fqMake', ('BindRole', 'call bqqLName source 0', 'call bqqLName source source'),
              ('BindRoleFlow', 'use_bqqLName in_source (lit 0x0)', 'use_bqqLName in_source in_source'))
        trial('fhLayers', ('BindSpoolDepth', 'a b d hb hd',
              'a b d hb ha'))
        trial('fhSpell', ('BindSpoolSpelling', 'loop p stop s v t',
              'loop stop stop s v t'))
        trial('fhPath', ('BindSpoolWritten', 's a m name valid',
              's a t name valid'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_fjInstall'])
        trial('fjInstall', ('BindFrameInstall', 'op u file data cap (made u)',
              'op u file data cap (initial u)'))
        trial('fjInstall', ('BindFrameInstall', '(fjRemove V Q copied start))',
              '(fjRemove V Q copied counted))'))
        trial = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose'])
        trial('bgDeliver', ('BindCertificate', '(locate u (plus j (lit bySource)))',
              '(locate u (plus j (lit bvEight)))'))
        trial('frSession', ('BindReportSession', 'locate file found named',
              'locate file found kind'))

    def test_report_window(self):
        # A declared scratch array cannot justify an unchecked cursor.
        # Keep implementation, flow and profile in sync for each challenge.
        trial = self.admitted_binder(self.proof_order('BindRole'), [
            'ArchLaw_fqTextReady', 'ArchLaw_fqNumReady', 'ArchLaw_fqFileReady', 'ArchLaw_fqPathReady'])
        widen = ('BindRole', 'limit = line + 616', 'limit = line + 617')
        trial('ArchFlow_bkReport', widen)
        trial('frBodyLaw', widen, ('BindRoleFlow', 'v_limit6 := plus at_bkrLine (lit 0x268)',
                                    'v_limit6 := plus at_bkrLine (lit 0x269)'))
        trial('fqMake', ('BindRole', 'limit = out + 264', 'limit = out + 265'),
              ('BindRoleFlow', 'v_limit3 := plus at_bkrPath (lit 0x108)',
               'v_limit3 := plus at_bkrPath (lit 0x109)'))
        trial('frAppendLaw', ('BindRole', 'store8 p 0', 'store8 out 0'),
              ('BindRoleFlow', 'write8 v_p3 (lit 0x0) (lit 0x0)', 'write8 in_out (lit 0x0) (lit 0x0)'))
        trial('fqCopyLaw', ('BindRole', 'out >= high goto bad\nc = load8 src', 'out >= src goto bad\nc = load8 src'),
              ('BindRoleFlow', 'lt in_out in_high\n      (read8 in_src', 'lt in_out in_src\n      (read8 in_src'))
        trial('fqLastLaw', ('BindRole', 'out >= high goto bad\ndigit = n', 'out >= n goto bad\ndigit = n'),
              ('BindRoleFlow', 'lt in_out in_high\n      (rem in_n', 'lt in_out in_n\n      (rem in_n'))
        trial('fqLastLaw', ('BindFenceLast', 'digit V S lit plus put p (rem n ten)',
                            'digit V S lit plus put p (rem p ten)'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_fqEquipLaw', 'ArchLaw_fqTrace'])
        trial('fqZone', ('BindFenceBounds', 'give line end apart', 'give p end apart'))
        trial('fqEquip', ('BindFenceLayout', 'table line g', 'table terms g'))

    def test_trailer_session(self):
        # Bind the two reads of the last row to the actual writer,
        # including its byte footprint and the length used to print.
        trial = self.admitted_binder(self.proof_order('BindRole'), [
            'ArchFlow_bkReport', 'ArchLaw_frReads'])
        lf = ('BindRole', 'store8 p 10', 'store8 p 9')
        trial('ArchFlow_bkReport', lf)
        trial('frBodyLaw', lf, ('BindRoleFlow', 'write8 v_p22 (lit 0x0) (lit 0xa)',
                                'write8 v_p22 (lit 0x0) (lit 0x9)'))
        trial('frBodyLaw', ('BindRole', 'call bkrNumber p bytes', 'call bkrNumber p stop'),
              ('BindRoleFlow', 'use_bkrNumber v_p17 in_bytes', 'use_bkrNumber v_p17 in_stop'))
        trial('frTrailerLaw', ('BindFramesFlow', 'v_row2 (lit bvEight) (fun (v_len4',
                               'v_row2 (lit bvZero) (fun (v_len4'))
        trial('frCompareLaw', ('BindReportChecked', '=> base p q eq endEq',
                               '=> base q p eq endEq'))
        trial('frField', ('BindReportField', '=> stay s p x (plus q o)',
                          '=> stay s q x (plus q o)'))
        trial('frStay', ('BindReportStay', 'r e p x m bus right',
                         'r z p x m bus right'))
        trial = self.admitted_binder(self.proof_order('BindText'), ['ArchLaw_frPlainText', 'ArchLaw_frPlainNumber'])
        trial('frLastLaw', ('BindReportDigit', 'digit V S lit plus put p (rem n ten)',
                            'digit V S lit plus put p (rem p ten)'))
        # Reaching a different session with a valid return is not enough.
        trial = self.admitted_binder(self.proof_order('BindText'), ['ArchLaw_frPhysical'])
        trial('frAcross', ('BindReportAcross', 'table n (plus log size) m v b ran',
                           'table n (plus log size) b v b ran'))
        trial('frReceipt', ('BindReportReceipt', 'file bytes table n log size (start',
                            'file size table n log bytes (start'))
        trial('frReceipt', ('BindReportReceipt', '(counted u) x (before u) (after u))',
                            '(counted u) x (after u) (after u))'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_frExchange'])
        trial('frExchange', ('BindReportExchange', 'file bytes x counted',
                             'file n x counted'))
        trial = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose'])
        trial('frSession', ('BindReportSession', 'upgrade file t trail checked',
                            'upgrade source t trail checked'))

    def test_log_table(self):
        # The length read from column two must be the one that was
        # parsed, not a second copy of the name pointer.
        trial = self.admitted_binder(self.proof_order('BindLabels'), [
            'ArchFlow_bklInsert_loop', 'ArchLaw_flReadLog', 'ArchLaw_flTable'])
        store = ('BindLabels', 'store64 entry n 8', 'store64 entry p 8')
        trial('ArchFlow_bklInsert_loop', store)
        trial('flChainLaw', store,
              ('BindLabelsFlow', 'v_entry17 (lit bvEight) in_n', 'v_entry17 (lit bvEight) in_p'))
        trial('flFresh', ('BindNoticeSaved', 'hit saved a e n', 'hit saved a e p'))
        trial('flProgress', ('BindNoticeProgress', 'table a n i t (undo', 'table a n i s (undo'))
        trial('flPublicLaw', ('BindNoticePublic', 'done s installed readback names',
                              'done t installed readback names'))
        # The paid-root rule imports both sides and joins them using
        # the same transcript. Change only one projection at a time.
        trial = self.admitted_binder(self.proof_order('BindRoots'), ['ArchLaw_flPhysical'])
        trial('flLineLaw', ('BindLookupFlow', 'read8 in_p (lit bvSix)', 'read8 in_p (lit bvFive)'))
        trial('flBoth', ('BindNoticeBoth', '(ref j) b t', '(ref j) m t'))
        trial('flFrame', ('BindNoticeSource', 'v (after u) nz list readback', 'v (before u) nz list readback'))
        trial('flFrame', ('BindNoticeSource', 'frames log size data bytes table n',
                          'frames log bytes data size table n'))

    def test_observation_transfer(self):
        # Re-pin the observer and both uses. Substituting a different
        # nonzero, operator, source, or buffer must not carry a receipt.
        trial = self.admitted_binder(self.proof_order('BindRedex'), [
            'ArchLaw_fjResolve', 'ArchLaw_fjInstall'])
        trial('fjResolve', ('BindFrameResolve', 'n v trailer hn hv', 'n v trailer hv hn'))
        trial('fjInstall', ('BindFrameInstall', 'fjResolve ftExchange frExchange V Q lit plus count',
                            'fjResolve ftExchange frExchange V Q lit sat count'))
        trial = self.admitted_binder(self.proof_order('BindTyping'), ['ArchLaw_bgCompose'])
        trial('bgDeliver', ('BindCertificate', '(upgrade (plus j (lit bySource))) session',
                            '(upgrade (plus j (lit bvEight))) session'))
        trial('bgDeliver', ('BindCertificate', 'advance u data table log size bytes n v positive counted',
                            'advance u data table log bytes size n v positive counted'))

    def test_packet_limits(self):
        # Bad bounds fit the same source language and same plan types.
        # Re-pin BOTH representations, including the widened last slot.
        tape = self.admitted_binder(self.proof_order('BindTape'), [
            'ArchFlow_bkTape_push', 'ArchLaw_brEnvelope', 'ArchLaw_ftInstalled'])
        push = ('BindTape', 'high = low + 4194296', 'high = low + 4194304')
        tape('ArchFlow_bkTape_push', push)
        tape('brEnvelope', push,
             ('BindTapeFlow', 'v_high73 := plus at_bktTerms (lit 0x3ffff8)',
              'v_high73 := plus at_bktTerms (lit 0x400000)'))
        tape('brEnvelope',
             ('BindTape', 'high = low + 4194288', 'high = low + 4194296'),
             ('BindTapeFlow', 'v_high66 := plus at_bktTerms (lit 0x3ffff0)',
              'v_high66 := plus at_bktTerms (lit 0x3ffff8)'))
        tape('brEnvelope',
             ('BindTape', 'high = low + 65528\nif frames > high goto bad\nstore64 frames floor',
              'high = low + 65536\nif frames > high goto bad\nstore64 frames floor'),
             ('BindTapeFlow', 'v_high42 := plus at_bktFloors (lit 0xfff8)',
              'v_high42 := plus at_bktFloors (lit 0x10000)'))
        tape('ftPathLaw', ('BindPacketWalk', 'write i u slot x', 'write i u top x'))

        stack = self.admitted_binder(self.proof_order('BindRedex'), [
            'ArchLaw_feLanes', 'ArchLaw_feWrites', 'ArchLaw_feTrail', 'ArchLaw_foCollectLaw'])
        stack('feWindowLaw', ('BindStackOrder', 'tr q w reg p pq k kw', 'tr q w reg q pq k kw'))
        stack('feTrail', ('BindStackAll', 'safe p guard', 'safe x guard'))
        stack('foCollect', ('BindRangeCollect',
              'table terms frames prim numbers layout', 'table frames terms prim numbers layout'))

    def test_packet_table(self):
        # A genuine code change must still be rejected after changing
        # its plan too. Neither rejection may rely on a stale digest.
        trial = self.admitted_binder(self.proof_order('BindTape'), [
            'ArchFlow_bkTape_loop', 'ArchLaw_ftInstalled', 'ArchLaw_ftLinked'])
        save = ('BindTape', 'store64 frames floor', 'store64 frames top')
        trial('ArchFlow_bkTape_loop', save)
        trial('brEnvelope', save,
              ('BindTapeFlow', 'write64 in_frames (lit bvZero) in_floor', 'write64 in_frames (lit bvZero) in_top'))
        trial('brEnvelope', ('BindTape', 'call bktCommit tag base table done', 'call bktCommit tag top table done'),
              ('BindTapeFlow', 'use_bktCommit v_tag17 in_base', 'use_bktCommit v_tag17 in_top'))
        # Now keep the implementation fixed and change only the proof.
        trial('ftStepLaw', ('BindPacketChoice', 'i (put s f z floor) h', 'i (put s f z top) h'))
        trial('ftLinked', ('BindPacketLink', '(before u) v (after u) readback valid', '(after u) v (after u) readback valid'))
        trial('ftStamped', ('BindPacketStamp', 'issue p base s m t w decl key', 'issue p base s m t w key decl'))
        trial('ftInstall', ('BindPacketState',
              'miss V S lit plus sat mul less get put nodes words table n m p x heap safe',
              'miss V S lit plus sat mul less get put nodes words table n m x p heap safe'))
        trial('ftLayer', ('BindPacketLayers', 'after nz saved', 'after nz looped'))
        trial = self.admitted_binder(self.proof_order('BindRedex'), ['ArchLaw_ftExchange'])
        trial('ftExchange', ('BindPacketExchange', 'upgrade u size bytes n v', 'upgrade u bytes size n v'))

    def test_entry_services(self):
        # Lowering, group scheduling and sectors are not abstract walks.
        # Check a source-only change, then change the plan in lockstep.
        trial = self.admitted_binder(self.proof_order('BindLower'), [
            'ArchFlow_blrJob', 'ArchFlow_bindLower_next', 'ArchLaw_dqReady'])
        # The first slot submits a directory, no longer one .s per job.
        source = ('BindLower', 'call bindSubmit source p 0', 'call bindSubmit source source 0')
        trial('ArchFlow_blrJob', source)
        trial('dqRelayStep', source,
              ('BindLowerFlow', 'use_bindSubmit in_source at_blrDirectory', 'use_bindSubmit in_source in_source'))
        # Compare the input buffer instead of the output against the first
        # slot. Even a matching flow plan must not let the submission vanish.
        trial('dqRelayStep',
              ('BindLower', 'if out != p goto added', 'if source != p goto added'),
              ('BindLowerFlow', 'eq v_out6 at_blrOutputs', 'eq in_source at_blrOutputs'))
        # The existing outer lower theorem sees this change first.
        trial('bcLower',
              ('BindLower', 'ok = call bindDrain\nif ok != 1', 'ok = call bindDrain\nif ok != 0'),
              ('BindLowerFlow', 'eq v_ok32 (lit 0x1)', 'eq v_ok32 (lit 0x0)'))
        trial('dqIssueStep', ('BindGroupsFlow', 'use_bindSubmit in_file (lit 0x0) in_base',
                              'use_bindSubmit in_file (lit 0x0) in_file'))
        trial('dqBatchStep', ('BindGroupsFlow', 'eq v_result41 (lit 0x0)', 'eq v_result41 (lit 0x1)'))
        trial('dqJointStep', ('BindJoinFlow', 'use_bindSubmit at_buFull', 'use_bindSubmit at_buRun'))
        trial('dqSectorsStep', ('BindWalkSector', 'hn count (lit bvOne)', 'hn count (lit bvZero)'))
        trial('dqBoard', ('BindWalkBoard', 'send name (lit bvZero) m', 'send name (lit bvZero) name'))
        trial('dqReady', ('BindWalkReady', 'ready rd slots submit reap', 'ready get slots submit reap'))
        trial('dqReady', ('BindWalkReady', 'priced q y s plus flush safe', 'priced q y initial plus flush safe'))

    def test_entry_endpoints(self):
        # The same sector count must reach the comparison. Substituting
        # the earlier price for the row count is a legal word operation.
        bad = ('BindMain', 'sectors = call bindProgram s records count',
               'sectors = call bindProgram s records priced')
        wrong = ('BindCommandBlockFlow', 'use_bindProgram in_s in_records v_count20',
                 'use_bindProgram in_s in_records v_priced26')
        main = self.admitted_binder(self.proof_order('BindMain'), [
            'ArchFlow_bindMain_direct', 'ArchLaw_bcPublish'])
        main('ArchFlow_bindMain_direct', bad)
        main('bcPublish', bad, wrong)
        review = self.admitted_binder(self.proof_order('BindReview'), [
            'ArchLaw_dpCommand', 'ArchLaw_dpJourney', 'ArchLaw_byBundle'])
        review('dpFold', ('BindBeforeFold', 'last work sectors q y s', 'last work priced q y s'))
        review('dpCover', ('BindBeforeEarn', 'batch v suffix P', 'batch u suffix P'))
        review('dpPrepare', ('BindBeforePrepared', 'batch initial route P', 'batch s route P'))
        review('dpExecute', wrong)
        review('dpExecute', ('BindBeforeOrder', 'bad direct initial v ni exit',
                            'bad direct opened v ni exit'))
        review('dpExecute', ('BindBeforeOrder', 'use sectors priced q y s x t w u',
                            'use sectors priced q y t x t w u'))
        review('dpTailProof', ('BindBeforeTail', 'z result u v ru', 'z result u t ru'))

    def test_review_implementation(self):
        challenge = self.admitted_binder(self.proof_order('BindReview'), [
            'ArchLaw_brReview', 'ArchLaw_byReviewed', 'ArchLaw_byPublication', 'ArchLaw_byBundle'])
        challenge('brReview',
                  ('BindReview', 'if ok == 0 goto bad\nok = call bindDrain',
                   'if line == 0 goto bad\nok = call bindDrain'),
                  ('BindReviewFlow', 'eq v_ok49 (lit bvZero)', 'eq at_brvHost (lit bvZero)'))
        challenge('brReview',
                  ('BindReview', 'if ok == 0 goto bad\nok = call bjIdle',
                   'if line == 0 goto bad\nok = call bjIdle'),
                  ('BindReviewFlow', 'eq v_ok51 (lit bvZero)', 'eq at_brvHost (lit bvZero)'))
        self.check_mutations([
            ('BindReviewed', 'BindReviewFlow', 'ret v_ok53', 'ret v_ok51', 'byReviews'),
            ('BindExit', 'BindExit', 'next sectors priced q yy s xx t ww u v sectorsNZ',
             'next sectors priced q yy t xx t ww u v sectorsNZ', 'byExitRule'),
            ('BindPublication', 'BindPublication', 'checked s x t run yes P',
             'checked s x t run matched P', 'byPassing'),
            ('BindLineStep', 'BindSubmitFlow', 'in_file (lit bvZero) v_line5',
             'in_file (lit bvZero) in_line', 'byLineLaw'),
            ('BindReviewLaw', 'BindReviewFlow', 'use_bnsSubmit at_brvTranslate',
             'use_bnsSubmit at_brvOutputs', 'brReview'),
            ('BindReviewLaw', 'BindReviewFlow', 'use_bnsSubmit at_brvHost',
             'use_bnsSubmit at_brvJournal', 'brReview')])

    def test_kernel_manifest(self):
        # The builder and the independent binder must request the same
        # complete order. The path buffers and argc guard cover it exactly.
        builder = (CHECK.parent.parent / 'Build.form').read_text()
        lowerer = (CHECK.parent / 'BindLower.form').read_text()
        expected, = re.findall(r'^string modules "([^"]+)"$', builder, re.M)
        observed, = re.findall(r'^string blrArchitecture "([^"]+)"$', lowerer, re.M)
        self.assertEqual(observed, expected)
        pin, *roots = observed.split()
        profile = (CHECK.parent.parent / 'Architecture.form').read_bytes()
        key, = re.findall(rb'^contract ([0-9a-f]{64})$', profile, re.M)
        self.assertTrue(profile.endswith(b'contract ' + key + b'\n'))
        self.assertEqual(pin, '2:' + hashlib.sha256(profile).hexdigest() + ':' + key.decode())
        for member in profile.split(b'\nmodule ')[1:]:
            self.assertIn(b'\nlaw ', member, member.split()[0])
        self.assertEqual(roots, re.findall(r'^module (\w+) ', profile.decode(), re.M))
        for name in ('blrSources', 'blrOutputs'):
            self.assertIn(f'space {name} {len(roots) * 4096}\n', lowerer)
        challenge = self.admitted_binder(self.proof_order('BindLower'),
                                         ['ArchLaw_bcLower', 'ArchFlow_bindLower_next', 'ArchLaw_dqReady'])
        limit = len(roots) + 2
        short = ('BindLower', f'if argc != {limit} goto bad', f'if argc != {limit-1} goto bad')
        challenge('ArchFlow_bindLower_next', short)
        challenge('bcLower', short, ('BindLowerFlow', f'eq in_argc (lit {limit:#x})',
                                    f'eq in_argc (lit {limit-1:#x})'))

    def test_binder_trust_boundary(self):
        # A fresh profile pin can authenticate an expanded trust list. Check
        # the allowed exception independently, on the modules actually linked.
        profile = (CHECK.parent / 'LinkProfile.form').read_bytes()
        arch, = re.findall(r"^    architecture='(2:[^']+)'$", CHECK.read_text(), re.M)
        pin, *linked = arch.split()
        approved, = re.findall(rb'^contract ([0-9a-f]{64})$', profile, re.M)
        self.assertTrue(profile.endswith(b'contract ' + approved + b'\n'))
        self.assertEqual(pin, '2:' + hashlib.sha256(profile).hexdigest() + ':' + approved.decode())
        rows = [line.split() for line in profile.decode().splitlines()]
        self.assertEqual(linked, [row[1] for row in rows if row[:1] == ['module']])
        self.assertEqual([row for row in rows if row[:1] == ['trust']],
                         [['trust', 'bindIO', '4', 'assume', 'ArchReady', 'ArchAll',
                           'ArchAll', 'ArchAny', 'ArchAny']])
        raw = []
        for stem in linked:
            unit = (CHECK.parent / (stem + '.form')).read_text()
            if re.search(r'^[ \t]*machine\b', unit, re.M):
                raw.append(stem)
        self.assertEqual(raw, ['BindHost'])

    def test_review_coverage(self):
        # Replay every required architecture law at its exact type. Check
        # both the submitted jobs and the propositions they ascribe.
        profile = (CHECK.parent / 'LinkProfile.form').read_text()
        expected = re.findall(r'^law (\w+) : (\w+)$', profile, re.M)
        self.assertEqual(len(expected), profile.count('\nlaw '))
        submission = (CHECK.parent / 'BindReview.form').read_text()
        groups = re.findall(r'^string brv(\w+) "Recheck\1.form endorsed\1"$', submission, re.M)
        self.assertEqual(groups, re.findall(r'^line = addr brv(\w+)$', submission, re.M))
        self.assertEqual(len(set(groups)), len(groups))
        found = []
        for key in groups:
            root = CHECK.parent / f'Recheck{key}.form'
            text = ' '.join(re.sub(r'#.*', '', root.read_text()).split())
            types, params, names = re.search(
                rf'def Endorsed{key} : Prop := forall \(P : Prop\), \((.*?) -> P\) -> P '
                rf'theorem endorsed{key} : Endorsed{key} := fun \(P : Prop\) '
                rf'\(send : (.*?) -> P\) => send (.*)$', text).groups()
            self.assertEqual(types, params)
            if key == 'Labels':
                self.assertIn('import BindReportComplete', text)
                self.assertIn('import BindByteComplete', text)
                self.assertEqual(names.split()[-4:],
                                 ['frPhysicalJob', 'fmPhysicalJob', 'fnPhysicalJob', 'fjInstalled'])
                self.assertEqual(types.split(' -> ')[-4:],
                                 ['FRPhysical', 'FMPhysical', 'FNPhysical', 'FJDevice'])
                self.assertIn('import BindFrameInstalled', text)
                device = (CHECK.parent / 'BindFrameInstalled.form').read_text()
                self.assertIn('theorem fjInstalled : FJDevice := fjInstall faSealLaw (faSize flReadLog foCount) fnPhysicalJob fhWrittenLaw fpLinked', device.splitlines())
                physical = (CHECK.parent / 'BindByteComplete.form').read_text()
                self.assertIn('theorem fmPhysicalJob : FMPhysical := fmPhysical frPhysicalJob',
                              physical.splitlines())
                self.assertIn('import BindInternComplete', text)
                heap = (CHECK.parent / 'BindInternComplete.form').read_text()
                self.assertIn('theorem fnPhysicalJob : FNPhysical := fnPhysical fqEquipLaw fqTrace foCollectLaw foLimit fmPhysicalJob fnHelpers '
                              '(fmNotice (bmWrites bmPoint bmGroupLaw) (bmSpare bmAway bmGroupLaw)) fiChecked',
                              ' '.join(heap.split()))
                closed = (CHECK.parent / 'BindReportComplete.form').read_text()
                self.assertIn('theorem frPhysicalJob : FRPhysical := frPhysical flPhysical',
                              closed.splitlines())
            if key == 'Source':
                self.assertIn('import BindPackage', text)
                self.assertEqual(names.split()[-2:], ['bgCompose', 'boCompose'])
                self.assertEqual(types.split(' -> ')[-2:], ['BGComposition', 'BOClause'])
            if key == 'Gate':
                self.assertIn('import BindCommonGate', text)
                self.assertEqual(names.split()[-1], 'byChecks')
                self.assertEqual(types.split(' -> ')[-1], 'BYChecks')
                gate = (CHECK.parent / 'BindCommonGate.form').read_text()
                self.assertIn('theorem byChecks : BYChecks := byBundle fsFixedLaw',
                              gate.splitlines())
            if key == 'Journal':
                self.assertIn('import BindJobCollected', text)
                self.assertEqual(names.split()[-1], 'bvCollected')
                self.assertEqual(types.split(' -> ')[-1], 'BVCollected')
                receipt = (CHECK.parent / 'BindJobCollected.form').read_text()
                self.assertIn('theorem bvCollected : BVCollected := dmReader dePlans bvJournal drAccess fuEntry',
                              receipt.splitlines())
            if key == 'Receipt':
                self.assertIn('import BindMacroClosure', text)
                self.assertEqual(names.split()[-1], 'diClose')
                self.assertEqual(types.split(' -> ')[-1], 'DIClause')
                receipt = (CHECK.parent / 'BindMacroClosure.form').read_text()
                self.assertIn('theorem diClose : DIClause := diCombine fySweep', receipt.splitlines())
            if key == 'Cursor':
                self.assertIn('import BindLifeCurrent', text)
                self.assertIn('import BindReportClosed', text)
                self.assertEqual(names.split()[-2:], ['bfCurrent', 'boReport'])
                self.assertEqual(types.split(' -> ')[-2:], ['BFLiving', 'BOReport'])
                report = (CHECK.parent / 'BindReportClosed.form').read_text()
                self.assertIn('theorem boReport : BOReport :=', report.splitlines())
                self.assertIn('take (boJoin bfCurrent beDelivered)', report)
                self.assertIn('send bhVisits bhChanges brTable bhFlat bmDecide', report)
                self.assertIn('dmStable dmStores dmSmall alloc scratch', report)
                self.assertIn('bfChain stable dmTrailLaw', report)
                closed = (CHECK.parent / 'BindLifeCurrent.form').read_text()
                self.assertIn('theorem bfCurrent : BFLiving := bfLiving bhVisits bhChanges bhWriters',
                              closed.splitlines())
            if key == 'Libraries':
                self.assertIn('import BindRecognized', text)
                self.assertEqual(names.split()[-1], 'ddBound')
                self.assertEqual(types.split(' -> ')[-1], 'DDBound')
                bound = (CHECK.parent / 'BindRecognized.form').read_text()
                self.assertIn('theorem ddBound : DDBound := ddConnect ddSerial', bound.splitlines())
            if key == 'Terms':
                self.assertIn('import BindTermChecked', text)
                self.assertEqual(names.split()[-3:], ['dtProject', 'dtClose', 'dtParse'])
                self.assertEqual(types.split(' -> ')[-3:], ['DTProject', 'DTClause', 'DTParse'])
                grammar = (CHECK.parent / 'BindTermChecked.form').read_text()
                self.assertIn('theorem dtParse : DTParse := dtClose dtProject', grammar.splitlines())
            found.extend(zip(names.split(), types.split(' -> '), strict=True))
        self.assertCountEqual(found, [*expected, ('bfCurrent', 'BFLiving'), ('boReport', 'BOReport'),
                                      ('boCompose', 'BOClause'), ('ddBound', 'DDBound'),
                                      ('dtParse', 'DTParse'), ('bvCollected', 'BVCollected'),
                                      ('byChecks', 'BYChecks'),
                                      ('diClose', 'DIClause'), ('frPhysicalJob', 'FRPhysical'),
                                      ('fmPhysicalJob', 'FMPhysical'),
                                      ('fnPhysicalJob', 'FNPhysical'), ('fjInstalled', 'FJDevice')])

    def test_review_sources(self):
        # A host check alone can elaborate holes and skip UTF-8 comments.
        # The independent Binder reconstructs complete terms from an ASCII
        # closure. Catch those differences before the full image replay.
        pending = list(CHECK.parent.glob('Recheck*.form'))
        self.assertTrue(pending)
        seen = set()
        while pending:
            path = pending.pop()
            if path in seen:
                continue
            seen.add(path)
            data = path.read_bytes()
            self.assertNotRegex(data, rb'[^\t\n -~]', path.name)
            text = re.sub(rb'#.*', b'', data)
            self.assertNotRegex(text, rb'\b_\b', path.name)
            for name in re.findall(rb'^import (\w+)$', text, re.M):
                pending.append(CHECK.parent / (name.decode() + '.form'))
        for name in ('BindAssemblyFlow', 'BindRatesFlow', 'BindContextFlow'):
            self.assertIn(CHECK.parent / (name + '.form'), seen)

    def test_all_loads(self):
        self.check_mutations([
            ('LoadGap', 'LoadGap', '=> lt x c -> LFalse', '=> lt x b -> LFalse', 'ldSeparate'),
            ('LoadNext', 'LoadNext', 'gap m n o ws wt', 'gap n n o ws wt', 'ldNext'),
            ('LoadInsert', 'LoadInsert', 'm o r (merge', 'm o o (merge', 'ldInsert'),
            ('LoadInsert', 'LoadInsert', 'df q (cd q (bc q qb))', 'df q (bc q qb)', 'ldInsert'),
            ('LoadPoint', 'LoadPoint', 'ih (inc p)', 'ih p', 'ldPoint'),
            ('LoadZeros', 'LoadZeros', '=> test q a XByte', '=> test q b XByte', 'ldZero'),
            ('LoadZeros', 'LoadZeros', 'test q b XByte b00 (m q))\n', 'test q b XByte b01 (m q))\n', 'ldZero'),
            ('LoadZeros', 'LoadZeros', '=> every q lo hi', '=> every a lo hi', 'ldExtent'),
        ])

    def test_byte_memory(self):
        self.check_mutations([
            ('ByteMatch', 'ByteCell', 'eq a q XByte c', 'eq a a XByte c', 'bmMiss'),
            ('ByteReload', 'ByteOperations', 'cut v b07', 'cut v b06', 'bmBack8'),
            ('ByteReload', 'ByteOperations', 'bmPush4 W eq inc cut m a v q', 'bmPush2 W eq inc cut m a v q', 'bmBack4'),
            ('ByteRead', 'ByteOperations', 'b00 (m (bmAt7 W inc a))', 'b00 (m (bmAt6 W inc a))', 'bmSame'),
            ('ByteBX', 'ByteState', 'cut v j', 'cut v b00', 'bmBX'),
            ('ByteBX', 'ByteState', 'bmTag tag r', 'bmTag tag tag', 'bmFlags'),
            ('ByteResponses', 'ByteState', 'bmJoin W (bmRam W m)', 'bmJoin W (bmIO W m)', 'bmPutRam'),
            ('ByteResponses', 'ByteDevice', 'bmResponse W m (out m p v)',
             'bmJoin W (out m p v) (bmRegs W m) (bmIO W m)', 'bmOutRam'),
            ('ByteStart', 'BytePort', 'entrySetup small', 'entrySetup big', 'bmUpSetup'),
            ('ByteBanned', 'BytePort', 'P pc n z d', 'P n n z d', 'bmNoPort'),
        ])

    def test_byte_specialization(self):
        # Neither an I/O-backed fetch nor dropping the new run budget
        # is the specialization of the proved boot and history contract.
        self.check_mutations([
            ('ByteApply', 'BytePlan', 'let byte := bmRam W;', 'let byte := bmIO W;', 'bmSpecialize'),
            ('WholeProceed', 'ByteIssued', '(addr start) s k', '(addr start) s (xMore k)', 'mwThen'),
        ])

    def test_concrete_ingress(self):
        self.check_mutations([
            ('InStart', 'InStart', 'both top home', 'both top top', 'iStart'),
            ('InBanner', 'InBanner', 'next m bp sp z', 'next m sp bp z', 'iBanner'),
            ('InPuts', 'InPuts', 'sp z arg z', 'sp z z z', 'iPuts'),
            ('InShow', 'InShow', 'hSecond W M e bp', 'hFirst W M e bp', 'iShow'),
            ('InShow', 'InShow', 'm p (addr hpLine)', 'm p (addr hpShow)', 'iShow'),
            ('InStatus', 'InStatus', '(hPtr W M e) welcome', '(hMsg W M e) welcome', 'iStatus'),
            ('InSent', 'InSent', 'next e (iText W M e m)', 'next e m', 'iSent'),
            ('InFocus', 'InFocus', '=> focus r y', '=> focus r x', 'iRight'),
        ])

    def test_generated_inventory(self):
        self.check_mutations([
            ('GatherForward', 'GatherForward', 'right r hy a b i o p g', 'right r hy b a i o p g', 'gForward'),
            ('GatherBackward', 'GatherBackward', '=> right m', '=> left m', 'gBackward'),
            ('GatherJoin', 'GatherJoin', 'join s t l r', 'join s t r l', 'gJoin'),
            ('GatherComplete', 'GatherComplete', 'join l r hl hr', 'join l l hl hl', 'gComplete'),
            ('GatherRow', 'GatherRow', 'pair lft rgt', 'pair lft lft', 'gChecked'),
            ('GatherEight', 'GatherEight', 'gJoin g h hg hh', 'gJoin h g hh hg', 'gOctet'),
            ('GatherPrint', 'GatherPrint', 'nExpose a b i o', 'nExpose a b o i', 'gPhoto'),
            ('GatherTape', 'GatherTape', 'ih (inc p)', 'ih p', 'gReadTape'),
            ('GatherSites', 'GatherSites', '=> h r u', '=> h r l', 'gReadScript'),
            ('GatherAgree', 'GatherAgree', 'load p b r', 'load p a l', 'gConsistent'),
        ])

    def test_granted_execution(self):
        self.check_mutations([
            ('PatrolQuiet', 'PatrolQuiet', 'row l e key', 'row i e key', 'paClean'),
            ('PatrolPages', 'PatrolPages', 'rows (event m pc) slots', 'rows a slots', 'paNotice'),
            ('PatrolJoin', 'PatrolJoin', 'events W M a d e b i o p', 'events W M a d e b o i p', 'paBoth'),
            ('PatrolOffer', 'PatrolOffer', 'base W M m bp sp q ax di si', 'base W M m bp sp q ax si di', 'paChoice'),
            ('PatrolOffer', 'PatrolOffer', 'kPlain W M e n x', 'kPlain W M e q x', 'paChoice'),
            ('PatrolMove', 'PatrolMove', 'kAppend W h g', 'kAppend W g h', 'paMove'),
            ('PatrolMove', 'PatrolMove', 'stable m pc loc', 'stable image pc loc', 'paMove'),
            ('PatrolPick', 'PatrolPick', 'accepted l s pc b n', 'accepted l s n b pc', 'paPick'),
        ])

    def test_hardware_application_mutations(self):
        self.check_mutations([
            ('HarborFile', 'HarborFile', 'advance hdr data seed text sites batch fixed before after shelf hear bridge run', 'advance data hdr seed text sites batch fixed before after shelf hear bridge run', 'hbPlaced'),
            ('HarborUpgrade', 'HarborUpgrade', 'route rows stock pin a b prefix eq', 'route rows stock pin b a prefix eq', 'hbUpgrade'),
            ('HarborLift', 'HarborLift', 'test ord stored reg io image ip order', 'test ord stored reg io image (inc ip) order', 'hbLift'),
            ('HarborTapes', 'HarborTapes', 'edge stop raw body calls rxNone paid plain prefix part', 'edge stop body raw calls rxNone paid plain prefix part', 'hbTapes'),
            ('HarborChart', 'HarborChart', 'let text := xJoin raw body;', 'let text := xJoin body raw;', 'hbChart'),
            ('HarborLock', 'HarborLock', 'mwWin W (roView W inc lit h hdr ro data text)', 'mwWin W (roView W inc lit h hdr ro text data)', 'hbWindow'),
            ('HarborLoad', 'HarborLoad', 'report (MWLoaded W M (bmRam W)', 'report (MWLoaded W M (bmIO W)', 'hbMemory'),
            ('HarborReady', 'HarborReady', 'lit byte inc image pc', 'lit byte inc image (inc pc)', 'hbReady'),
            ('HarborCall', 'HarborCall', 'mwAtSetup a b', 'mwAtSetup b a', 'hbFinite'),
            ('HarborReady', 'HarborReady', 'roAdd W window view', 'roAdd W window window', 'hbReady'),
            ('HarborPair', 'HarborPair', 'stop stored reg io image event', 'stop io reg stored image event', 'hbPass'),
            ('HarborFeed', 'HarborFeed', 'voServe base rows hardware', 'voServe base (fun (a b : XTape) => rows b a) hardware', 'hbFeed'),
            ('HarborSail', 'HarborSail', 'file cost watch arg start s run', 'file cost watch arg (event image ip) s run', 'hbSail'),
        ])

    def test_initial_stack(self):
        self.check_mutations([
            ('FootRoot', 'FootRoot', 'enter e p xNone', 'enter e p (xMore xNone)', 'fpRoot'),
            ('FootCall', 'FootCall', 'pay e p q xNone zCredit zCredit', 'pay e p q xNone zCredit xNone', 'fpCall'),
            ('FootChild', 'FootChild', 'zExtend W M e p q xNone', 'zExtend W M e p q (xMore xNone)', 'fpChild'),
            ('FootChild', 'FootChild', 'zero child puts', 'zero child main', 'fpChild'),
            ('FootBegin', 'FootBegin', 'both top home', 'both top top', 'fpBegin'),
            ('FootSend', 'FootSend', '(hResume W M e) (addr hpPuts) arg', '(hMainSP W M e) (addr hpPuts) arg', 'fpSend'),
            ('FootSend', 'FootSend', '(addr hpPuts) arg', '(addr hpPuts) (addr xZero)', 'fpSend'),
            ('FootSplice', 'FootSplice', 'move a i x w end u (kAppend W xs extra)',
             'move a i x w end u (kAppend W extra xs)', 'fpAppend'),
        ])

    def test_installed_console(self):
        self.check_mutations([
            ('LitRead', 'LitRead', '=> hit r hd', '=> hit r hc', 'lbConstants'),
            ('LitCode', 'LitCode', '(extend W base hold) code', '(extend W base hold) pre', 'lbCode'),
            ('LitTable', 'LitTable', 'hbShow xDrop xArg1', 'hbShow xDrop xDrop', 'lbRows'),
            ('LitPhrases', 'LitPhrases', 'hWarningOk)\n        (kLit W M e hpWarning)',
             'hWarningOk)\n        (kLit W M e hpWelcome)', 'lbStrings'),
            ('LitDynamic', 'LitDynamic', 'mode y ip (Q ip)', 'mode ip y (Q ip)', 'lbDynamic'),
            ('LitMode', 'LitMode', 'test zero one', 'test one one', 'lbFlag'),
            ('LitNumeric', 'LitNumeric', 'bf0 bff bff bff', 'bf8 bff bff bff', 'lbNumeric'),
            ('LitRestored', 'LitRestored', 'restore m p v', 'restore m v p', 'lbRestored'),
        ])

    def test_instruction_steps(self):
        self.check_mutations([
            ('TickExit', 'TickExit', 'ix2 b74 d', 'ix2 b75 d', 'ixExit'),
            ('TickShift', 'TickShift', 'hp W M e n (q', 'hp W M e n (p', 'ixMove'),
            ('TickFall', 'TickFall', 'shift W M e n', 'shift W M e mid', 'ixPass'),
            ('TickFirst', 'TickFirst', 'xVisit W pc b (xEnd W inc pc b)', 'xVisit W pc b pc', 'ixFirst'),
            ('TickSplice', 'TickSplice', 'b c s u t h g', 'b c s s t h g', 'ixPair'),
            ('TickSplice', 'TickSplice', 'kAppend W h g', 'kAppend W g h', 'ixPair'),
            ('TickHardware', 'TickHardware', 'op rest g loc', 'op rest rest loc', 'ixDevice'),
            ('TickPrepend', 'TickPrepend', 'issue s u t m', 'issue s t t m', 'ixPush'),
        ])

    def test_joint_installation(self):
        self.check_mutations([
            ('JointStrings', 'JointStrings', 'urInitStrings W M times more', 'urInitStrings W M more times', 'jvInitStrings'),
            ('JointMode', 'JointMode', 'nInitMode W M get put narrow alu sys cr lo hi', 'nInitMode W M get put narrow alu sys cr hi lo', 'jvInitMode'),
            ('JointOutput', 'JointOutput', 'above send wide rep sleep reply)\n      (urInitOutput', 'above wide send rep sleep reply)\n      (urInitOutput', 'jvInitOutput'),
            ('JointAssemble', 'JointAssemble', 'dRegisters dRandom dEvents;', 'dRegisters dRandom dRandom;', 'jvBoard'),
            ('JointIssue', 'JointIssue', 'mount photo W M event', 'mount photo W M (fun (m : M) => event image)', 'jvStart'),
            ('JointIssue', 'JointIssue', 'mount photo W M event deck', 'mount photo W M (fun (m : M) (at : W) => event m pc) deck', 'jvStart'),
            ('JointExtract', 'JointExtract', 'nContrast sites (gPrint batch)', 'nContrast sites prefix', 'jvImage'),
            ('JointExtract', 'JointExtract', 'pin W M addr byte inc win', 'pin W M addr byte inc base', 'jvImage'),
        ])

    def test_live_fetch(self):
        self.check_mutations([
            ('FreshMemory', 'FreshMemory', 'h bp sp w a cx', 'h bp sp w cx a', 'frMemStore'),
            ('FreshWrite', 'FreshWrite', 'XPairP h (ok w a)', 'XPairP h (ok w v)', 'frStores'),
            ('FreshDivide', 'FreshDivide', 'bits dx cx', 'bits ax cx', 'frDivide'),
            ('FreshMemory', 'FreshMemory', 'read base) w m a', 'read base) b08 m a', 'frMemLoad'),
            ('FreshMemory', 'FreshMemory', 'frMemLoad b08 xZero', 'frMemLoad b04 xZero', 'frMemory'),
            ('FreshFirst', 'FreshFirst', 'die mode b p m bp sp pc', 'die mode b p m bp sp ax', 'frFirst'),
            ('FreshCombine', 'FreshCombine', 's t h (fault r',
             's t (kAppend W h (xVisit W mid c mid (xDone W))) (fault r', 'frTrim'),
            ('FreshJoin', 'FreshJoin', 'trim W M byte inc e ok keep mode pc mid b c',
             'trim W M byte inc e ok keep mode pc mid b b', 'frJoin'),
        ])

    def test_mixed_refetch(self):
        self.check_mutations([
            ('StreamReturn', 'StreamReturn', 'signal m bp sp pc ax di si', 'signal m bp sp pc ax si di', 'stPort'),
            ('StreamEmit', 'StreamEmit', 'peripheral d q enabled decoded', 'peripheral d q decoded enabled', 'stPeripheral'),
            ('StreamFault', 'StreamFault', '=> k n d', '=> k n c', 'stFail'),
            ('StreamModes', 'StreamModes', '=> exit cut', '=> op cut', 'stResult'),
            ('StreamAppend', 'StreamAppend', 'kAppend W q v', 'kAppend W v q', 'stAppend'),
            ('StreamPacket', 'StreamPacket', 'use p ticks', 'use p (xDone W)', 'stPacket'),
            ('StreamProject', 'StreamProject', 'same (o W M XTest v k)', 'same k', 'stShare'),
            ('StreamErase', 'StreamErase', 'device d enabled decoded', 'plain decoded', 'stRead'),
        ])

    def test_native_bindings(self):
        # A valid service body cannot be reused at another entry or in
        # another slot. Keep the rest of the native bank unchanged.
        self.check_mutations([
            ('UprightPanic', 'UprightPanic', 'b05 b10 b00))) bp sp',
             'b06 b10 b00))) bp sp', 'urFatal'),
            ('UprightCpu', 'UprightCpu', 'xState W M (pack (ram m) (bx m) (dev m)) bp sp (addr b06',
             'xState W M (pack (ram m) (bx m) (dev m)) bp sp (addr b07', 'urFeature'),
            ('UprightBankStrings', 'UprightBankStrings', 'urMake W M pckCopy entrykCopy',
             'urMake W M pckFill entrykCopy', 'urInitStrings'),
            ('UprightBankRegisters', 'UprightBankRegisters', 'urMake W M pckRoot entrykRoot',
             'urMake W M pckSwitch entrykRoot', 'urInitRegisters'),
        ])

    def test_native_console(self):
        self.check_mutations([
            ('OutletBoard', 'OutletBoard', 'row : dOutput m pc', 'row : dRegisters m pc', 'odRoots'),
            ('OutletStop', 'OutletStop', 'hit : P pckHalt', 'hit : P pcputByte', 'odHLeaf'),
            ('OutletPrint', 'OutletPrint', 'h : P pcputByte entryputByte', 'h : P pcputByte entrykHalt', 'odPrinted'),
            ('OutletPrint', 'OutletPrint', 'outputFramePutByteMask W M send)) => h',
             'outputFramePutByteMask W M wide)) => h', 'odPrinted'),
            ('OutletThere', 'OutletThere', 'grant W M inc e small big', 'grant W M inc e big small', 'odPermit'),
            ('OutletGrant', 'OutletGrant', 'takeRow a b xArg1', 'takeRow b a xArg1', 'odGrant'),
            ('OutletHardware', 'OutletHardware', '(quiet be9)', '(quiet bf4)', 'odTerminal'),
            ('OutletHardware', 'OutletHardware', '=> print m)', '=> halt m)', 'odTerminal'),
        ])

    def test_native_dispatch(self):
        self.check_mutations([
            ('DriveCarry', 'DriveCarry', 'dfCarryNo xArg2 dfHit', 'dfYes xId kCF (xFeedsId kCF)', 'dfCarry'),
            ('AutoKeys', 'AutoKeys', 'eq : DEq W a pc', 'eq : DEq W pc pc', 'nMatch'),
            ('AutoSearch', 'AutoSearch', 'equal (addr a) pc Z', 'equal (addr b) pc Z', 'nSearch'),
            ('AutoNo', 'AutoNo', 'miss : NHit W M addr port inc env deck m pc l', 'miss : NHit W M addr port inc env deck m sp l', 'nNo'),
            ('AutoNext', 'AutoNext', 'pair vo (act', 'pair vi (act', 'nNextProof'),
            ('AutoLocate', 'AutoLocate', 'use a b i o d p g row', 'use a a i o d p g row', 'nLocate'),
            ('AutoIndex', 'AutoIndex', 'let out := KReady W M (d e) e b', 'let out := KReady W M (d e) e a', 'nValid'),
            ('AutoBus', 'AutoBus', '=> use l m bp sp ax', '=> use l m bp bp ax', 'nRequest'),
            ('AutoYes', 'AutoYes', 'hit : NHit W M addr port inc env deck m pc l', 'hit : NHit W M addr port inc env deck m ax l', 'nYes'),
        ])

    def test_native_inventory(self):
        self.check_mutations([
            ('NativeCount', 'NativeCount', 'dfNo xArg2 knC dfCX', 'dfNo xArg2 knC dfSI', 'dfCount'),
            ('NativeAccumulator', 'NativeAccumulator', 'dfNo xArg4 knCA dfAX', 'dfNo xArg4 knCA dfCX', 'dfAccumulator'),
            ('NativePanel', 'NativePanel', 'nCell W M a b i o d p g) :=', 'nCell W M a a i o d p g) :=', 'nMake'),
            ('NativeVectors', 'NativeVectors', 'dState W M (kStore W M e m a', 'dState W M (kStore W M e m sp', 'nVectorsOne'),
            ('NativeSave', 'NativeSave', 'let m0 := kStore W M e m (SaveFrameSpill W M e) sp', 'let m0 := kStore W M e m (SaveFrameSpill W M e) bp', 'nSys'),
            ('NativeRestore', 'NativeRestore', 'finish (sys m0f (read b20))', 'finish (sys m0f (read b60))', 'nPop'),
            ('NativeSleep', 'NativeSleep', 'reply (byte b00) m', 'reply (byte b01) m', 'nStop'),
            ('NativeStore', 'NativeStore', 'ih (xWr W M XTest e w m d a)', 'ih (xWr W M XTest e w m a d)', 'nStoreLoop'),
            ('NativeDraw', 'NativeDraw', 'zero (dec cx) (next', 'zero (inc cx) (next', 'nTry'),
            ('NativePrefix', 'NativePrefix', 'scan di si (zf XTest) (nBit zf prior)', 'scan si di (zf XTest) (nBit zf prior)', 'nPrefix'),
        ])

    def test_native_registers(self):
        self.check_mutations([
            ('UprightAllow', 'UprightAllow', 'action ok keep m bp sp pc', 'action ok keep m bp pc sp', 'urGranted'),
            ('UprightTuple', 'UprightTuple', 'whole m bp sp pc ax di si dx cx r8 r9',
             'whole m bp sp pc ax di si dx cx r9 r8', 'urFull'),
            ('UprightRestore', 'UprightRestore',
             'dState W M ram bp stack target ax di si dx cx r8 r9 (carry fg) xFalse;',
             'dState W M ram bp stack target ax di si dx cx r8 r9 xFalse (carry fg);', 'urRestoreLanding'),
            ('UprightDraw', 'UprightDraw', 'dState W M (pack (ram m) (bx m) t)',
             'dState W M (pack (ram m) (bx m) (dev m))', 'urTry'),
            ('UprightPort', 'UprightPort', 'portOut (dev m) b70 (lo8 (zx32 di))',
             'portOut (dev m) b70 (lo8 (zx32 si))', 'urWall'),
            ('UprightStore', 'UprightStore', 'a d si dx z r8 r9', 'a d si dx z r9 r8', 'urStoreLoop'),
            ('UprightTransfer', 'UprightTransfer', '(inc i) (inc j)', '(inc i) j', 'urCopy'),
            ('UprightWrite', 'UprightWrite', 'send be9 (low di) t2', 'send be9 (low si) t2', 'urPutByte'),
        ])

    def test_paid_stack(self):
        self.check_mutations([
            ('MeterEnter', 'MeterEnter', 'sub (zBaseAt u)', 'sub u', 'smEnter'),
            ('MeterPush', 'MeterPush', 'node child u r t', 'node child u r r', 'smCall'),
            ('MeterPush', 'MeterPush', 'out (kStore W M e m q n)', 'out (kStore W M e m q pc)', 'smCall'),
            ('MeterPop', 'MeterPop', 'let link := kUp W M e bp', 'let link := kUp W M e sp', 'smReturn'),
            ('MeterPop', 'MeterPop', 'up u P (up (xMore u)', 'up u P (up u', 'smReturn'),
            ('MeterFold', 'MeterFold', 'works s pc b n', 'works s pc b pc', 'smStep'),
            ('MeterSplit', 'MeterSplit', 'give v l s (xDone W) pc b n', 'give v l s (xDone W) pc b pc', 'smHere'),
            ('MeterSplit', 'MeterSplit', 'n prefix) q bytes', 'n (xVisit W pc b n prefix)) q bytes', 'smLater'),
        ])

    def test_path_extension(self):
        self.check_mutations([
            ('ExtendEmpty', 'ExtendEmpty', 'seed v l s) ep reg', 'seed v l s) reg ep', 'eEmpty'),
            ('ExtendEmpty', 'ExtendEmpty', '=> base j) st', '=> base (xMore j)) st', 'eStop'),
            ('ExtendAppend', 'ExtendAppend', 'move a i x w end u (kAppend W xs extra)',
             'move a i x w end u (kAppend W extra xs)', 'eAppend'),
            ('ExtendRestart', 'ExtendRestart', 'accept w end u extra suffix ended ready',
             'accept w end u extra suffix ended regular', 'eRestart'),
            ('AskSweep', 'AskSweep', 'ih e o (kRun W M p x)', 'ih e o x', 'aScan'),
            ('AskSweep', 'AskSweep', 'deny pc b n e o p allow why offer reason no',
             'deny pc b n e o p why allow offer reason no', 'aScan'),
            ('ExtendBoost', 'ExtendBoost', 'KPhysical W M cpu early s mid first :=',
             'KPhysical W M cpu early s mid h :=', 'eOrigin'),
            ('ExtendBoost', 'ExtendBoost', 'policy e xId mid v i u xs path;',
             'policy e xId mid v i mid xs path;', 'eBoost'),
        ])

    def test_physical_converse(self):
        self.check_mutations([
            ('MirrorStart', 'MirrorStart', 'kNext W M cpu read a c m', 'kNext W M cpu read a a m', 'mrBegin'),
            ('MirrorHeadStep', 'MirrorHeadStep', 'use s (xDone W)', 'use u (xDone W)', 'mrRoot'),
            ('MirrorCarry', 'MirrorCarry', 'accept m (xVisit W pc b n pre)', 'accept m pre', 'mrEarlier'),
            ('MirrorCarry', 'MirrorCarry', '=> P (xVisit W pc b n x)', '=> P x', 'mrEarlier'),
            ('MirrorCarry', 'MirrorCarry', 'n x) (xVisit W pc b n y)', 'n x) y', 'mrEarlier'),
            ('MirrorSplit', 'MirrorSplit', 'step j (xCount W v)', 'step (xCount W v) j', 'mrSplit'),
            ('MirrorReorder', 'MirrorReorder', 'prefix second first', 'prefix first second', 'mrSwap'),
            ('MirrorBeyond', 'MirrorBeyond', 'late pc b n rest gap path', 'early pc b n rest gap path', 'mrLate'),
        ])

    def test_physical_launch(self):
        self.check_mutations([
            ('VoyageInitial', 'VoyageInitial', 'xHolds after', 'xHolds before', 'voFixed'),
            ('VoyageBegin', 'VoyageBegin', 'path mid xVisibleId', 'path t xVisibleId', 'voBegin'),
            ('VoyageCommon', 'VoyageCommon', 'fetch s mid out first h', 'fetch s mid out first ticks', 'voJoin'),
            ('VoyageContinue', 'VoyageContinue', 'history more final tail walk', 'history more final more walk', 'voExtend'),
            ('VoyageAnswer', 'VoyageAnswer', 'ahead w end u extra path', 'ahead w end u h path', 'voAnswer'),
            ('VoyageAhead', 'VoyageAhead', 'next out vis live', 'next t vis live', 'voProceed'),
            ('VoyageRoute', 'VoyageRoute', 'setup go path out ticks here', 'setup go path mid ticks here', 'voCreate'),
            ('VoyageInventory', 'VoyageInventory', '=> ready', '=> pass', 'voSelect'),
        ])

    def test_read_only(self):
        self.check_mutations([
            ('LockGrow', 'LockGrow', 'u LFalse nb nh', 'u LFalse nb nb', 'roDecide'),
            ('LockBlock', 'LockBlock', 'height := xEnd W inc p t', 'height := p', 'roBlock'),
            ('LockUnion', 'LockUnion', 'h (ldMax W lt b) sb', 'h (ldMax W lt a) sb', 'roTaller'),
            ('LockWindow', 'LockWindow', 'rxSeries h hdr he', 'rxSeries h data he', 'roWindow'),
            ('LockCeiling', 'LockCeiling', 'dg q (cd q (bc q h))', 'dg q (bc q h)', 'roCeiling'),
            ('LockFind', 'LockFind', 'data fd (lit ro)', 'data fd (lit h)', 'roFind'),
            ('LockFix', 'LockFix', 'agree q covered P start', 'agree r covered P start', 'roFixed'),
            ('LockTrack', 'LockTrack', 'last t out live visible m', 'last out t live visible m', 'roTrack'),
            ('LoadStart', 'LoadStart', 'start locked grow lift', 'start win grow lift', 'ldStart'),
            ('LockProof', 'LockProof', 'send re ceiling', 'send stop ceiling', 'roProof'),
        ])

    def test_resolved_steps(self):
        self.check_mutations([
            ('RelAdvance', 'RelAdvance', 'plus i j l n b00', 'plus i j l b00 b00', 'raAdvance'),
            ('RelTarget', 'RelTarget', 'plus i j l a b c d', 'plus i j l a b c c', 'raTarget'),
            ('RelTaken', 'RelTaken', 'kAdd W M e base', 'kAdd W M e (kLit W M e pc)', 'raBranch'),
            ('RelSearch', 'RelSearch', 'use q (fHere a b i o', 'use q (fHere a b o i', 'raSearchOne'),
            ('RelScope', 'RelScope', '=> right m', '=> left m', 'raExact'),
            ('RelVisit', 'RelVisit', 'done p (fun', 'done (kPlain W M e n i) (fun', 'raVisit'),
            ('RelStep', 'RelStep', 'xVisit W pc b n rest', 'xVisit W n b pc rest', 'raChange'),
            ('RelPath', 'RelPath', 'fSeed W M addr other', 'fSeed W M addr rows', 'raTransfer'),
        ])

    def test_segment_copy(self):
        self.check_mutations([
            ('InstallNext', 'InstallMap', 'bmSet W eq m p a', 'bmSet W eq m (inc p) a', 'rxMore'),
            ('InstallNext', 'InstallMap', 'k (inc p) (bmSet W eq m p a)', 'k (inc p) m', 'rxMore'),
            ('InstallIssued', 'InstallIssued', 'plain (RXOut u R) plain', 'paid (RXOut u R) plain', 'rxIssued'),
            ('InstallNext', 'InstallMap', 'k (inc p) (rxBefore W prior p)', 'k (inc p) prior', 'rxMore'),
            ('InstallProject', 'InstallProject', 'nPair s t', 'nPair t s', 'rxPair'),
            ('InstallRAM', 'InstallRAM', 'p old) reg io', 'p old) reg old', 'rxWritten'),
            ('InstallFrame', 'InstallMap', 't p m q) (m q)', 't p m q) (m p)', 'rxUntouched'),
            ('InstallSplit', 'InstallSplit', '=> ih (inc x)', '=> ih x', 'rxEnd'),
        ])

    def test_slot_separation(self):
        self.check_mutations([
            ('CellPoint', 'CellPoint', 'callerf8 basef0', 'basef0 callerf8', 'ctPoint'),
            ('CellPermit', 'CellPermit', 'permit p j room', 'permit p i room', 'ctPermit'),
            ('CellLast', 'CellLast', 'h5 h6 h7', 'h5 h6 h6', 'ctLast'),
            ('CellChain', 'CellChain', 'saBegin W M e i', 'saBegin W M e b00', 'ctIndex'),
            ('CellRank', 'CellRank', '=> g h', '=> f h', 'ctBackward'),
            ('CellBreak', 'CellBreak', 'ij q ri', 'ij q rj', 'ctBreak'),
            ('CellAdvance', 'CellAdvance', 'ctFirst W inc a', 'ctFirst W inc b', 'ctTrans'),
            ('CellProof', 'CellProof', 'ordered i j l r diff', 'ordered i i l l diff', 'ctBuild'),
        ])

    def test_span_protection(self):
        self.check_mutations([
            ('SpanThread', 'SpanThread', 'go (inc p) k tail', 'go p k tail', 'saThread'),
            ('SpanBytes', 'SpanBytes', 'tr endPC p6 p7 h6', 'tr endPC p5 p7 h6', 'saBytes'),
            ('SpanDepth', 'SpanDepth', 'use resume38 frame30 ptr28', 'use resume38 ptr28 frame30', 'saDeeper'),
            ('SpanFixed', 'SpanFixed', 'saCap) b04 lWidth4', 'saCap) b02 lWidth2', 'saFixed'),
            ('SpanGate', 'SpanGate', 'field raLen6 b06 raCount6', 'field raLen2 b02 raCount2', 'saGate'),
            ('SpanBudget', 'SpanBudget', 'sbGrow1 (xMore xNone) (xMore xNone)', 'sbGrow1 (xMore xNone) xNone', 'sbGate'),
            ('SpanAccess', 'SpanAccess', 'step j (addr (xMore j))', 'step j (addr j)', 'saStride'),
            ('SpanClear', 'SpanClear', 'ih (inc p) (rxBefore W prior p)', 'ih (inc p) prior', 'saClear'),
        ])

    def test_stable_observations(self):
        self.check_mutations([
            ('AskAnswer', 'AskDevice', 'AStable Z -> AQuestion', 'AQuestion', 'aQuestions'),
            ('AskAnswer', 'AskAnswer', 'deny (yes ok)', 'deny (yes deny)', 'aQuestions'),
            ('AskOffers', 'AskOffers', 'window) m bp sp Z yes', 'window) m sp bp Z yes', 'aOffers'),
            ('AskOffers', 'AskOffers', 'ask e y g check m bp sp', 'ask e y g check m sp bp', 'aOffers'),
            ('AskSweep', 'AskSweep', 'move a u x z last t', 'move e u x z last t', 'aScan'),
            ('AskOpening', 'AskOpening', 'finish z last t h', 'finish z last s h', 'aOpening'),
            ('AskContinue', 'AskContinue', 'all w end u (kAppend W h extra)',
             'all w end u (kAppend W extra h)', 'aContinuing'),
            ('AskContinue', 'AskBranch', 'reach w end u (kAppend W h extra)',
             'reach w end u extra', 'aContinuing'),
            ('AskRecover', 'AskRecover', '(reach mid prefix) k reg finite scan every)',
             '(reach mid prefix) (xMore k) reg finite scan every)', 'aRecover'),
            ('AskRestore', 'AskRestore', 'use mid prefix z last t h boot',
             'use mid h z last t h boot', 'aRestore'),
        ])

    def test_static_origins(self):
        self.check_mutations([
            ('WardQueue', 'WardQueue', 'first mx', 'first my', 'wdTrack'),
            ('WardQueue', 'WardQueue', 'second my', 'second mx', 'wdTrack'),
            ('WardFence', 'WardFence', 'table W addr (addr a)', 'table W addr (addr b)', 'wdResolve'),
            ('WardConnect', 'WardConnect', 'hl hm)', 'hl hn)', 'wdJoin'),
            ('WardConnect', 'WardConnect', 'hu hn)', 'hu hm)', 'wdJoin'),
            ('WardMember', 'WardMember', 'never q (same (lt q) later)', 'never q later', 'wdPlace'),
            ('WardLength', 'WardLength', 'saAdvance a t z slice', 'saAdvance a t a slice', 'wdCut'),
            ('WardExclude', 'WardExclude', 'eq : DEq W (addr a) q', 'eq : DEq W (addr b) q', 'wdTable'),
        ])

    def test_whole_execution(self):
        self.check_mutations([
            ('WholeLeaves', 'WholeLeaves', 'eq p q P', 'eq p p P', 'mwFirst'),
            ('WholeUnion', 'WholeUnion', 'k noS noT', 'k noS noS', 'mwJoin'),
            ('WholeFind', 'WholeFind', 'b fin (addr a)', 'b fin (addr b)', 'mwLayout'),
            ('WholeLoad', 'WholeLoad', '=> h r b', '=> h r l', 'mwSeparate'),
            ('WholeCover', 'WholeCover', 'win left grow front', 'win left grow body', 'mwCover'),
            ('WholePrefix', 'WholePrefix', 'cTapeSetup (mwAtLeaf a b)', 'cTapeSetup (mwAtLeaf b a)', 'mwAtSetup'),
            ('WholeRestrict', 'WholeRestrict', 'whole bp sp ax', 'whole sp bp ax', 'mwRestrict'),
            ('WholePhoto', 'WholePhoto', 'nContrast s (gPrint batch)', 'nContrast s s', 'mwPhoto'),
            ('WholeProceed', 'WholeProceed', 'arg (addr start) s boot', '(inc arg) (addr start) s boot', 'mwThen'),
            ('WholeAperture', 'WholeAperture', 'use a b prefix link', 'use b a prefix link', 'mwAperture'),
        ])

    def test_round_execution(self):
        self.check_mutations([
            ('RoundProject', 'RoundArguments', 'tShort bba b00)) raw ->', 'tShort bbb b00)) raw ->', 'wArguments'),
            ('RoundLegal', 'RoundChecks', 'ax raw -> WLow W M e bor shr ip sp ->', 'ax raw -> WLow W M e bor shr ip ip ->', 'wLegal'),
            ('RoundPin', 'RoundData', 'JFull W inc win q -> HEq', 'JFull W inc win (inc q) -> HEq', 'wReadAny'),
            ('RoundInputs', 'RoundData', 'tid m -> TKernelData W M e frame task tid n', 'tid m -> TKernelData W M e frame task task n', 'wCarry'),
            ('RoundKept', 'RoundKept', 'ip n tid raw) :=', 'ip n ax raw) :=', 'wAfter'),
            ('RoundSanitize', 'RoundSanitize', 'ip n ax (ySanitize W M e band bor raw)) :=', 'ip n ax raw) :=', 'wSanitized'),
            ('RoundRegisters', 'RoundRegisters', 'bp sp ip ax di si dx r8 r9 saved :=', 'bp sp ip ax di si dx r8 r8 saved :=', 'wRegisters'),
            ('RoundAt', 'RoundAt', 'dx ip r8 r9 saved) :=', 'dx sp r8 r9 saved) :=', 'wAt'),
            ('RoundJoin', 'RoundJoin', 'raw ip start task tid :=', 'raw ip start task task :=', 'wJoin'),
            ('RoundDoor', 'RoundDoor', 'QCertified code tpTrap', 'QCertified code tpVec', 'wDoor'),
            ('RoundConnect', 'RoundResult', 'ip := kSlot W M e pc b02;', 'ip := kSlot W M e pc b01;', 'wConnect'),
        ])

    def test_round_receipts(self):
        # All individual trap spans and the handler remain valid; the
        # measured last CALL still has to be joined to the actual entry.
        self.missing_receipt('Visited', 'installedCall')

    def test_tid_execution(self):
        self.check_mutations([
            ('TidUpdate', 'TidPrimitive', 'W (tLoc W M e n d) n) next', 'W n (tLoc W M e n d)) next', 'tBranch'),
            ('TidUpdate', 'TidPrimitive', '(kSub W M e x y)) v', '(kSub W M e y x)) v', 'tSat'),
            ('TidNested', 'TidPrimitive', 'bp slot landing di si)', 'bp slot landing si di)', 'tCall2'),
            ('TidChanged', 'TidRam', '(tSet W r d x)', '(tSet W r d (r d))', 'tWriteLive'),
            ('TidUnwind', 'TidStack', '(kUp W M e (kDown W M e slot))) link', '(kUp W M e slot)) link', 'tLinkRead'),
            ('TidAct', 'TidSection', 'go (a m) (b (put m))', 'go (a m) (b m)', 'tAct'),
            ('TidDecode', 'TidTable', 'tgSelect)) b32 ->', 'tgSelect)) b31 ->', 'tSelector'),
            ('TidReport', 'TidResult', 'TReply W M go I e frame task tid bp', 'TReply W M go I e frame task task bp', 'tReport'),
            ('TidSubtract', 'TidOffset', '(xS8 b30))) (kLit W M e (xS8 b02))', '(xS8 b30))) (kLit W M e (xS8 b01))', 'tASCII'),
            ('TidRespect', 'TidProtect', '(place d) q) -> P xFalse', '(place d) q) -> P xTrue', 'tConserve'),
        ])

    def test_tid_receipts(self):
        # Alter only the read-only dispatch byte. No opcode, relocation,
        # instruction length, table length or ELF address has changed.
        data = bytearray(KERNEL.read_bytes())
        table, _ = locate(KERNEL, 'Gate_Table')
        self.assertEqual(data[table + 186], ord('2'))
        data[table + 186] = ord('3')
        candidate = self.work / KERNEL.name
        candidate.write_bytes(data)
        self.check(candidate, kernel=True, error='string mismatch: Gate_Table')

        # Make source and ELF agree on a changed dispatch (39 <-> 186).
        # Source equality alone is no longer enough for acceptance.
        script = self.staged_checker()
        routes = script.parent.parent / 'Routes.form'
        text = routes.read_text()
        marker = 'pid : 39;\n  tid : 186;'
        self.assertEqual(text.count(marker), 1)
        routes.write_text(text.replace(marker, 'pid : 186;\n  tid : 39;'))
        self.assertEqual(data[table + 39], ord('1'))
        data[table + 39], data[table + 186] = ord('2'), ord('1')
        candidate.write_bytes(data)
        table_old = KERNEL.read_bytes()[table:table + 512].decode('ascii')
        table_new = data[table:table + 512].decode('ascii')
        proxy = self.interpose(lowering=True, file='Linux.s', edits=[(table_old, table_new)])
        log = self.check(candidate, kernel=True, script=script, compiler=proxy, error=PROOF)
        self.assertIn('declaration symbolsRead failed type checking', log)

    def test_tid_omission(self):
        self.missing_receipt('Routed', 'installedTid')

    def test_tid_rows(self):
        # Replace one required row by its real, independently proved
        # predecessor. Both bundles are valid individually, not here.
        proxy = self.interpose(root='Routed.form', file='Taken.form',
                               edits=[('\n  op10\n', '\n  op9\n')])
        log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
        self.assertIn('declaration selectedLookup failed type checking', log)

    def test_return_execution(self):
        self.check_mutations([
            ('ReturnEnter', 'ReturnEnter', 'go (hInput W M e m bp sp', 'go (hInput W M e m bp bp', 'yEnter'),
            ('ReturnResume', 'ReturnResume', 'go (yAtResume W M e m bp sp ax)', 'go (yAtResume W M e m bp sp sp)', 'yResume'),
            ('ReturnCons', 'ReturnTruth', '(zf f) prog (no f)', '(zf f) (no f) prog', 'yCons'),
            ('ReturnSameRead', 'ReturnMemory', 'HEq W (f d) (yRead W M e m sp d)', 'HEq W (f d) (yRead W M e m sp b98)', 'ySameRead'),
            ('ReturnFields', 'ReturnMemory', 'HEq W (f b90) (yUserCS', 'HEq W (f ba8) (yUserCS', 'yFields'),
            ('ReturnSafe', 'ReturnMemory', 'keep (yPatched W M e put band bor m sp tag)', 'keep (yPatched W M e put band bor m tag sp)', 'ySafe'),
            ('ReturnFast', 'ReturnPop', 'b7b b05) xTrue', 'b7b b05) xFalse', 'yFast'),
            ('ReturnSlow', 'ReturnPop', 'field m sp xFalse)', 'field m sp xTrue)', 'ySlow'),
            ('ReturnPanic', 'ReturnDead', 'go (hHere W M e m bp sp', 'go (hHere W M e m bp bp', 'yPanic'),
        ])

    def test_interrupt_frame_position(self):
        # The frame spans 22 words below the linked top of the boot stack.
        # Reject the former top even if the downward stride is unchanged,
        # and reject reading the next slot in place of the bottom slot.
        self.check_mutations([
            ('RequireVisitStorage', 'HeadStack',
             'def hStackHigh (j : XByte) : XByte := b1c',
             'def hStackHigh (j : XByte) : XByte := b1b', 'hPoint'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 b60 b1c;', 'hPoint'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 b70 b1c;', 'hPoint'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 b80 b1c;', 'hPoint'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 b90 b1c;', 'hPoint'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 ba0 b1c;', 'hPoint'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 bb0 b1c;', 'hPoint'),
            ('RequireVisitStorage', 'VisitPosition', 'sub b00 bc0 b08 bf8',
             'sub b00 b20 b08 bf8', 'qFrame1'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 b20 b1a;', 'hPoint'),
            ('RequireVisitStorage', 'HeadPoints', 'let top := lit b00 bc0 b1c;',
             'let top := lit b00 b50 b1c;', 'hPoint'),
            ('RequireVisitStorage', 'VisitPosition', 'add b50 bbf b00',
             'add b50 bbf b08', 'qShifted22'),
        ])

    def test_trap_execution(self):
        self.check_mutations([
            ('VisitEvents', 'VisitTrigger', 'R (x2 b0f b05) (keSysHW W M e put flags install) ->', 'R (x2 b0f b06) (keSysHW W M e put flags install) ->', 'qSysReady'),
            ('VisitOriginalMask', 'VisitOriginalMask', 'let a := put b0b m raw', 'let a := put b0b m z', 'qMaskedOrigin'),
            ('VisitDelivery', 'VisitDelivery', 'pc) code (qUser', 'pc) pc (qUser', 'qRaiseOne'),
            ('VisitTimer', 'VisitTimer', 'timer : QBit (qTest W M e m sp b78 b20)', 'timer : QBit (qTest W M e m sp b78 b21)', 'qTimer'),
            ('VisitLabel', 'VisitLabel', 'qFrameRead W M e m b78', 'qFrameRead W M e m b70', 'qLabelProof'),
            ('VisitChoice', 'VisitChoice', 'sp b70 b0f) xTrue', 'sp b70 b0f) xFalse', 'qSignal'),
            ('VisitSnapshot', 'VisitSnapshot', 'qSnap W M e put m sp', 'qSnap W M e put m bp', 'qSnapshot'),
            ('VisitStride', 'VisitStride', 'qSlotAddress hi lo', 'qSlotAddress lo hi', 'qIndex'),
            ('VisitInvoke', 'VisitInvoke', 'hPush W M e m sp (lit qResume)', 'hPush W M e m sp (lit qGate)', 'qDirect'),
        ])

    def test_trap_receipts(self):
        # Find the unique direct CALL between bootSnapshot and bootValidate
        # that lands on kernelTrap. Both addresses are in the same text LOAD.
        data = KERNEL.read_bytes()
        start, _ = locate(KERNEL, 'bootSnapshot')
        stop, _ = locate(KERNEL, 'bootValidate')
        target, _ = locate(KERNEL, 'kernelTrap')
        sites = [p for p in range(start, stop - 4) if data[p] == 0xe8
                 and p + 5 + struct.unpack_from('<i', data, p + 1)[0] == target]
        self.assertEqual(len(sites), 1)
        end, _ = locate(KERNEL, 'bootSys')
        for offset, name in [(sites[0] + 1, 'trapTarget'), (end - 1, 'trapVectors')]:
            with self.subTest(name=name):
                # Change only the displacement or the last slot's padding.
                broken = bytearray(data)
                broken[offset] ^= 1
                candidate = self.work / KERNEL.name
                candidate.write_bytes(broken)
                if name == 'trapTarget':
                    # The live-file pass rejects the redirected CALL even before
                    # quotation. Also force a bad proposition with the original
                    # ELF so the type-level destination check stays exercised.
                    self.check(candidate, kernel=True,
                               error='CALL destination differs from fk_1_kernelTrap')
                    proxy = self.interpose(root='Visited.form', file='Visited.form', edits=[
                        ('theorem trapTarget : QCallSite (x5 be8',
                         'theorem trapTarget : QCallSite (x5 be9')])
                    log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
                else:
                    log = self.check(candidate, kernel=True, error=PROOF)
                self.assertIn(f'declaration {name} failed type checking', log)

        # Even when every individual vector, span and target is proved,
        # omitting the application to the actual code must fail closed.
        self.missing_receipt('Visited', 'installedTraps', 'installedCall')

    def stage_work_gate(self, src):
        # Let Bash expand the actual pin list, including newly staged inputs.
        model = src / 'check-model.sh'
        shutil.copyfile(CHECK.parent.parent / model.name, model)
        inputs = model.read_text().split('inputs() (', 1)[1].split('\n)', 1)[0]
        args = inputs.split('sha256sum -- ', 1)[1].rsplit('| sha256sum', 1)[0]
        paths = subprocess.check_output(['bash', '-c', r"printf '%s\n' " + args], text=True)
        for item in map(Path, paths.splitlines()):
            target = self.work / item
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(item, target)
        return model

    def staged_checker(self):
        # The linked Binder now has to pass the same work and model checks
        # even when the kernel source or machine library is the mutant.
        script = self.work / CHECK
        shutil.copytree(CHECK.parent, script.parent)
        self.stage_work_gate(script.parent.parent)
        shutil.copy2('form', self.work / 'form')
        for src in CHECK.parent.parent.glob('*.form'):
            shutil.copyfile(src, script.parent.parent / src.name)
        return script

    def interpose(self, *, lowering=False, root='', file='', edits=(), control=False, snapshot=False,
                  provider=False, wrong_kind=False, false_success=False):
        """Supply a fault between two *real* Form invocations, for refusal tests only.

        In lowering tests give the checker the genuine pin-matching compiler
        output of the original sources, then edit the private .s file. This
        tests the independent parser and theorem even if a backend reports
        success on a wrong result. Never add an injection path to the gate.
        """
        proxy = self.work / 'fault'
        proxy.write_text(f'''#!/usr/bin/python3
import os
from pathlib import Path
import shutil
import subprocess
import sys

form = {str(Path('form').resolve())!r}
args = [form, *sys.argv[1:]]
file = Path({file!r})
edits = {edits!r}


def change():
    text = file.read_text()
    for old, new in edits:
        if text.count(old) != 1:
            raise ValueError(old)
        text = text.replace(old, new)
    file.write_text(text)


if {lowering!r} and args[1:3] == ['--assembly-set', '--architecture'] and Path(args[4]).is_absolute():
    # Only the guest set has an absolute source. Do not intercept the
    # compiler's own Binder. The set writes every .s into this private cwd.
    assert Path(args[4]).name == 'Entry.form' and args[5] == '.'
    args[4] = str(Path({str(CHECK.parent.parent.resolve())!r}) / 'Entry.form')
    if edits:
        subprocess.run(args, check=True)
        change()
        sys.exit(0)
if args[1] == '--proof-frame' and args[2] == {root!r}:
    if {false_success!r}:
        # Keep the name, report, action tags, byte lengths, de Bruijn
        # scope, source and frame mutually consistent, but claim Type : Type.
        # This job has no importers. No concurrent compiler relies on it.
        src, frame = Path(args[2]), Path(args[3])
        prefix = src.read_bytes() + b'\\ndef ReplayProbe : Type := '
        src.write_bytes(prefix + b'Prop\\n')
        log = subprocess.check_output(args)
        assert b'checked ReplayProbe by term\\n' in log
        blob = frame.read_bytes()
        pair = lambda tag, x: tag.to_bytes(8, 'little') + x.to_bytes(8, 'little')
        assert blob[-48:] == pair(0, 1) + pair(0, 0) + pair(7, 0)
        frame.write_bytes(blob[:-32] + pair(0, 1) + pair(7, 0))
        src.write_bytes(prefix + b'Type\\n')
        sys.stdout.buffer.write(log)
        sys.exit(0)
    if {provider!r}:
        other = Path({str(self.work)!r})
        shutil.copyfile(args[2], other / args[2])
        log = subprocess.check_output(args, cwd=other)
        (other / 'control').write_bytes(log)
        shutil.copyfile(other / args[3], args[3])
        sys.stdout.buffer.write(log)
        sys.exit(0)
    if {wrong_kind!r}:
        subprocess.run(args, check=True)
        frame = Path(args[3])
        data = frame.read_bytes()
        assert data[-16:] == (8).to_bytes(16, 'little')
        frame.write_bytes(data[:-16] + (7).to_bytes(16, 'little'))
        sys.exit(0)
if args[1] in ('--check', '--proof-frame') and args[2] == {root!r}:
    if {snapshot!r}:
        for src in Path.cwd().glob('*.form'):
            shutil.copyfile(src, Path({str(self.work)!r}) / src.name)
    change()
    if {control!r}:
        target = {control!r} if isinstance({control!r}, str) else file
        with open({str(self.work / 'control')!r}, 'w') as out:
            subprocess.run([form, '--check', target], stdout=out, check=True)
os.execv(form, args)
''')
        proxy.chmod(0o700)
        return proxy

    def missing_receipt(self, module, theorem, *dependents):
        # Omit consumers as well so the remaining module is well typed.
        # The publisher itself must detect the absent checked receipt.
        edits = [(f'theorem {name} :', f'# omitted {name} :') for name in (theorem, *dependents)]
        proxy = self.interpose(root=module + '.form', file=module + '.form', edits=edits)
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=f'incomplete machine evidence: {module}.{theorem}')

    def test_return_receipts(self):
        # Preserve all distances and all generated code. Change just
        # STC to CLC in the guard cascade, then CLC to STC on fallback.
        data = KERNEL.read_bytes()
        slow, _ = locate(KERNEL, 'bootIret')
        self.assertEqual(data[slow-3:slow+1], bytes.fromhex('f9 eb 01 f8'))
        for offset in (slow - 3, slow):
            with self.subTest(offset=offset):
                broken = bytearray(data)
                broken[offset] ^= 1
                candidate = self.work / KERNEL.name
                candidate.write_bytes(broken)
                log = self.check(candidate, kernel=True, error=PROOF)
                self.assertIn('declaration returnBytes failed type checking', log)

        self.missing_receipt('Returned', 'installedReturns')

    def test_user_access(self):
        self.check_mutations([
            ('UserExpose', 'UserExpose', 'check z -> USame W (rd z b0c)', 'check z -> USame W (rd z b15)', 'uExpose'),
            ('UserConvey', 'UserConvey', ': UGrant W M e n cr v a :=', ': UGrant W M e n cr v v :=', 'uRelay'),
            ('UserAway', 'UserAway', 'uStore W M e n a x) :=', 'uStore W M e n v x) :=', 'uUnchanged'),
            ('UserEpoch', 'UserEpoch', 'UResume W M n ip r t', 'UResume W M m ip r t', 'uEpoch'),
            ('UserFaultState', 'UserFaultState', 'let cr2 := uRegister W M lit ctrl b02', 'let cr2 := uRegister W M lit ctrl b03', 'uPageFault'),
            ('UserAdmit', 'UserAdmit', '=> f v x l))', '=> g v x l))', 'uAdmit'),
            ('UserReadCR', 'UserReadCR', 'b02 pcreadFault entryreadFault :=', 'b03 pcreadFault entryreadFault :=', 'uCR2'),
            ('UserCommit', 'UserCommit', 'uUpdate W M e h m) n :=', 'uUpdate W M e l m) n :=', 'uCommitted'),
            ('UserDecline', 'UserDecline', 'uFailed W v x l uOutside', 'uFailed W v x l b06', 'uNoDoor'),
        ])

    def test_page_execution(self):
        self.check_mutations([
            ('PageArithmetic', 'PageArithmetic', 'jEndSum W M e v c;', 'jEndSum W M e v v;', 'jCalculate'),
            ('PageResolve', 'PageResolve', 't W zero res', 't W res zero', 'jResolve'),
            ('PageShortLeave', 'PageShortLeave', '(kUp W M e sp) ret out;', '(kUp W M e sp) ret bp;', 'jLimitEnd'),
            ('PageEnter', 'PageEnter', 'xZero) v how ok', 'xZero) how v ok', 'jEnter'),
            ('PageTurn', 'PageTurn', 'jSat W M e x y);', 'jSat W M e y x);', 'jTurn'),
            ('PageMasked', 'PageMasked', 'let ps := lit (uByte b80);', 'let ps := lit (uByte b01);', 'jMasked'),
            ('PageBegin', 'PageBegin', 'jWrite W M e p a jkVA v;', 'jWrite W M e p a jkVA how;', 'jHomes'),
            ('PagePin', 'PagePin', 'JPin W M e mem inc win m I q b :=', 'JPin W M e mem inc win m I b b :=', 'jPin'),
            ('PageFuture', 'PageFuture', 'JFuture W M e I cr v a (uSlot W M e v z b0c)', 'JFuture W M e I cr v a (uSlot W M e v y b0c)', 'jFuture'),
            ('PageService', 'PageService', 'once m bp sp pc live', 'once m sp bp pc live', 'jService'),
        ])

    def test_page_receipts(self):
        script = self.staged_checker()

        # The source and the ELF still agree. Starting the real walk at
        # bit 38 instead of 39 must conflict with the four-level profile.
        src = script.parent.parent / 'Pages.form'
        original = src.read_text()
        proc = original.index('proc pgWalk va create\n')
        stmt = original.index('shift = 39\n', proc, original.index('\nend\n', proc))
        src.write_text(original[:stmt] + original[stmt:].replace('shift = 39', 'shift = 38', 1))
        data = bytearray(KERNEL.read_bytes())
        start, _ = locate(KERNEL, 'fk_2_pgWalk')
        end, _ = locate(KERNEL, 'fk_2_pgPermitted')
        ins = bytes.fromhex('48 c7 c0 27 00 00 00 48 89 45 e0')
        self.assertEqual(data.count(ins, start, end), 1)
        data[data.index(ins, start, end) + 3] = 38
        candidate = self.work / KERNEL.name
        candidate.write_bytes(data)
        # The normal compiler rejects the stale source pin. Even a backend
        # that supplied a valid original assembly would disagree with this
        # new source, and a consistent alteration still violates the proof.
        self.check(KERNEL, kernel=True, script=script, error='kernel lowering failed:')
        stale = self.interpose(lowering=True)
        self.check(KERNEL, kernel=True, script=script, compiler=stale,
                   error='source or lowering mismatch: Pages')
        proxy = self.interpose(lowering=True, file='Pages.s',
                               edits=[('movq $39,%rax', 'movq $38,%rax')])
        log = self.check(candidate, kernel=True, script=script, compiler=proxy, error=PROOF)
        self.assertIn('declaration issuedInit failed', log)
        src.write_text(original)

        # RET does not *execute* its sequential successor. The measured
        # extent of its instruction bytes must still end at exactly that PC.
        profile = script.parent / 'PageActions.form'
        profile_text = profile.read_text()
        key = 'jpValid jbValid jpInvalid'
        self.assertEqual(profile_text.count(key), 1)
        profile.write_text(profile_text.replace(key, 'jpValid jbValid jpAfterLimit'))
        log = self.check(KERNEL, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration measuredLimit failed', log)
        profile.write_text(profile_text)

        # The two profiles are no longer independent of execution. Keep
        # the leaf proofs intact, then omit each final application in turn.
        self.missing_receipt('Measured', 'installedPages')
        self.missing_receipt('Measured', 'measured', 'installedPages')

    def test_stack_laws(self):
        self.check_mutations([
            ('StackCost', 'StackCost', 'pack fu ft fq', 'pack fu fr fq', 'zPay'),
            ('StackSpend', 'StackSpend', 'zSpentExact zThrice zNThrice', 'zSpentExact zTwice zNTwice', 'zWalkPays'),
            ('StackEntry', 'StackEntry', 'zOpen u r', 'zOpen r u', 'zEntryOpen'),
            ('StackSafety', 'StackSafety', 'zWithin (zBottom p u)', 'zWithin (zBaseAt u)', 'zRegion'),
            ('StackSend', 'StackSend', 'm sp n) bp sp', 'm sp pc) bp sp', 'zSend'),
            ('StackRestore', 'StackRestore', 'let q := loc (zBaseAt u)', 'let q := loc (xMore u)', 'zRestore'),
            ('StackHomes', 'StackHomes', 'zSHBare zSH0 zSH1', 'zSHBare zSH1 zSH0', 'zEnters'),
            ('StackFetch', 'StackFetch', 'mem fp st target head', 'mem st fp target head', 'zFetch'),
        ])

    def test_output_prefix(self):
        self.check_mutations([
            ('HeadTurn', 'HeadTurn', 'linePut saved bp sp v', 'linePut saved bp sp q', 'hRunTurn'),
            ('HeadReturn', 'HeadReturn', 'linePuts m bp sp q ok', 'linePuts m bp sp ret ok', 'hRunPuts'),
            ('HeadSlots', 'HeadSlots', 'pc (result caller)', 'pc (result ret)', 'hRuleLeave'),
            ('HeadData', 'HeadData', 'cons p v s (hsdPresent', 'cons (inc p) v s (hsdPresent', 'hToString'),
            ('HeadPacket', 'HeadPacket', 'act m bp sp di ok', 'act m bp sp bp ok', 'hRuleHalt'),
            ('HeadPoints', 'HeadPoints', 'resume frame ptr data link', 'resume frame data ptr link', 'hPoint'),
            ('HeadState', 'HeadState', 'nz (lit hpRefuse) (lit hpCheck)', 'nz (lit hpCheck) (lit hpRefuse)', 'hProgress'),
            ('HeadLoopObs', 'HeadLoopObs', 'logged pushed v goal', 'logged pushed q goal', 'hLogLoop'),
        ])

    def test_generated_dispatch(self):
        self.check_mutations([
            ('DriveFeeds', 'DriveFeeds', '(dfArg5 l live)', '(dfArg6 l live)', 'dFeeds'),
            ('DriveSearch', 'DriveSearch', 'eq (addr a) pc P', 'eq (addr b) pc P', 'dSearch'),
            ('DriveShape', 'DriveShape', 'pair vo (plan', 'pair vi (plan', 'dStep'),
            ('DriveNext', 'DriveNext', 'table l live pc (pick', 'table l live sp (pick', 'dResolve'),
            ('DriveBlocks', 'DriveBlocks', 'dFiniteJoin l r (dFiniteBody', 'dFiniteJoin r l (dFiniteBody', 'dFiniteBlock'),
            ('AskSweep', 'AskSweep', 'step pc b n h j', 'step n b pc h j', 'aScan'),
            ('DriveTogether', 'DriveTogether', 'fetch s mid out first h', 'fetch s mid out h first', 'dContinue'),
        ])

    def test_raw_state(self):
        self.check_mutations([
            ('SaveGate', 'SaveGate', 'kaSeq W M (kaIP', 'kaSeq W M (kaCS', 'kaTraces'),
            ('RestoreGate', 'RestoreGate', '(carry cf)', '(carry xFalse)', 'kpPopReady'),
            ('ModeGate', 'StartupMode', 'sys b04 m a', 'sys b03 m a', 'bzPagesRun'),
            ('VectorGate', 'EntryImage', 'b6a b00 b6a b00 be9 b29', 'b6a b00 b6a b00 be9 b28', 'kwVector0'),
            ('EntropyGate', 'EntropyGate', 'a b c d p n s m h (zero n)', 'a b c d n p s m h (zero n)', 'knRungetEntropy'),
            # These change a shared helper, not just one proof occurrence.
            ('SaveLayout', 'SaveGate', 'let dst := kDown', 'let dst := kUp', 'fspSaveLayout'),
            ('VectorLayout', 'VectorGate', 'kAddr W M e b52 b04', 'kAddr W M e b53 b04', 'kvlError'),
            ('GateEdges', 'GateEdges', 'kAddr W M e b30 b04', 'kAddr W M e b31 b04', 'keSysReady'),
        ], unique=False)

    def test_boot_progress(self):
        self.check_mutations([
            ('ColdPages', 'ColdPages', 'xZero)) xFalse xTrue cx)',
             'xZero)) xTrue xFalse cx)', 'cPages'),
            ('ColdGates', 'ColdGates', 'xZero))) xFalse xTrue cx)',
             'xZero))) xTrue xFalse cx)', 'cGates'),
            ('ColdLong', 'ColdLong', 'b21 b00 b00 b00)) (kLit W M e (x4 b70',
             'b21 b00 b00 b00)) (kLit W M e (x4 b71', 'cLong'),
            ('ColdBXLong', 'ColdBXLong', 'CToken W M get (narrow arg)',
             'CToken W M get arg', 'cBXLong'),
            ('ColdTarget', 'ColdTarget', 'cReturn) (xEnd W inc',
             'cReturn) (xEnd W (fun (x : W) => x)', 'cReturnPC'),
            ('ColdCall', 'ColdBoundary', 'kStore W M e m sp (kLit W M e cReturn)',
             'kStore W M e m sp (kLit W M e cSite)', 'cFrame'),
            ('ColdFinite', 'ColdFinite', 'cFin10 bfa bfc bc7 b05',
             'cFin10 bfb bfc bc7 b05', 'cTapeSetup'),
        ])

    def test_permission_choice(self):
        self.check_mutations([
            ('LimitBytes', 'LimitBytes', 'dec p7 Z', 'dec p6 Z', 'lScan8'),
            ('LimitMasks', 'LimitMasks', '=> need ok y1', '=> need ok x1', 'lPairs'),
            ('LimitPrefix', 'LimitPrefix', 'deny pc b n e', 'deny n b pc e', 'lResult'),
            ('LimitVisit', 'LimitVisit', 'fGuard W M e g (fAway W inc win) m bp sp',
             'fGuard W M e g (fAway W inc win) m sp bp', 'lMove'),
            ('LimitKernel', 'LimitKernel', 'run pick test e xId mid k finite',
             'run pick test e xId s k finite', 'lKernel'),
        ])

    def test_write_guards(self):
        self.check_mutations([
            ('PageFrame', 'PageFrame', 'RPut W M keep put ->\n      ok b04 (kgLit',
             'RPut W M keep put ->\n      ok b01 (kgLit', 'pageFrameSetup'),
            ('FrameBinary', 'Footprint', 'ok b08 (xAlu W M XTest e b01 bp',
             'ok b01 (xAlu W M XTest e b01 bp', 'fOpOK'),
            ('FrameEntry', 'Footprint', 'ok b08 (xAlu W M XTest e b02 sp',
             'ok b08 (xAlu W M XTest e b02 bp', 'fEnterBareOK'),
            ('FrameCall', 'Footprint', 'ok b08 (xAlu W M XTest e b02 sp',
             'ok b04 (xAlu W M XTest e b02 sp', 'fCall0OK'),
            # LEAVE/RET must not silently gain a store.
            ('ControlRows', 'ControlOpsView', 'xResult W M O e k m (xRd',
             'xResult W M O e k (xWr W M O e b08 m bp ax) (xRd', 'xReturnOK'),
            ('ModeFrame', 'ModeFrame', '(ok b04 di) ->', '(ok b04 si) ->', 'modeFramePages'),
            ('RandomFrame', 'RandomFrame', '(permit : ok b01 di), Q)',
             '(permit : ok b01 si), Q)', 'randomFrameentropyByte'),
            ('DispatchFrame', 'DispatchFrame', 'keep (out b20 a v)', 'keep a', 'dispatchFrameTrap'),
            ('SaveFrame', 'SaveFrame', 'ok b08 (kDown W M e cursor)',
             'ok b08 (kUp W M e cursor)', 'SaveFrameSys'),
        ])

    def check(self, path, *, kernel=False, script=CHECK, error=None, compiler='./form', units=None):
        args = ['kernel', path] if kernel else ['linux', path, 'CloseProbe']
        if units is not None:
            args.append(units)
        result = subprocess.run(['bash', script, compiler, *args], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout
        if error is None:
            self.assertEqual(result.returncode, 0, log)
            self.assertRegex(log, r'Form: checked [1-9]\d+ linked machine propositions\s*\Z')
        else:
            self.assertNotEqual(result.returncode, 0, log)
            self.assertNotIn(COUNT, log)
            self.assertIn(error, log)
            self.assertNotIn('proof arguments across Form frames', log)
            if not error.startswith(PROOF):
                self.assertNotIn(PROOF, log)
        return log

    def flip(self, path, offset, mask=1, error=PROOF):
        data = bytearray(path.read_bytes())
        data[offset] ^= mask
        candidate = self.work / path.name
        candidate.write_bytes(data)
        self.check(candidate, kernel=path == KERNEL, error=error)

    def test_linux(self):
        self.check(LINUX)
        start, flags = locate(LINUX, 'fk_0_probe')
        data = LINUX.read_bytes()
        # Match the first raw call, jne and load32 with displacement in probe.
        for name, pattern, delta in [('call', '48 c7 c1 00 00 00 00 e8', 8),
                                     ('branch', '48 39 c8 0f 85', 5),
                                     ('load', '8b 40 04', 2)]:
            with self.subTest(name=name):
                self.flip(LINUX, data.index(bytes.fromhex(pattern), start, start + 128) + delta)
        self.assertEqual(data[flags], 5)
        self.flip(LINUX, flags, 2, 'invalid ELF load permissions or layout')

    def test_source(self):
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        source = self.work / 'CloseProbe.form'
        shutil.copyfile(CHECK.parent.parent / source.name, source)
        self.check(LINUX, script=script)
        text = source.read_text()
        self.assertEqual(text.count('const RANGE 436'), 1)
        source.write_text(text.replace('const RANGE 436', 'const RANGE 437'))
        self.check(LINUX, script=script, error=PROOF)

    def test_execution_contract(self):
        # These are well-typed changes to the calculus, not to quoted bytes.
        # The unchanged real artifact must no longer pass the linked gate.
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        shutil.copyfile(CHECK.parent.parent / 'CloseProbe.form', self.work / 'CloseProbe.form')
        self.check(LINUX, script=script)
        mutations = [
            ('LiveView', 'pc z di si dx cx r8 r9 xFalse', 'pc z di si dx cx r8 z xFalse'),
            ('LiveOperands', 'XReads xKeep (sCapture', 'XReads xDrop (sCapture'),
            ('FetchView', 'k (inc p)))', 'k p))'),
            ('TraceRun', 'r (xRun W M n e u s) t rest ->', 'r (xRun W M pc e u s) t rest ->'),
        ]
        for name, before, after in mutations:
            with self.subTest(root=name):
                file = script.parent / (name + '.form')
                body = file.read_text()
                self.assertEqual(body.count(before), 1)
                file.write_text(body.replace(before, after))
                self.check(LINUX, script=script, error=PROOF)
                file.write_text(body)
        # A false receipt tying this real row to an empty mask must fail
        # even when the bytes and the library themselves are unchanged.
        quote = script.parent / 'QuoteRows.awk'
        original = quote.read_text()
        pos = '    decision=guard'
        self.assertEqual(original.count(pos), 1)
        quote.write_text(original.replace(pos, '    guard="fNone"\n' + pos))
        self.check(LINUX, script=script, error=PROOF)
        # Keep the exact footprint, but give a decision for a different one.
        pos = '    emit("DReady "'
        self.assertEqual(original.count(pos), 1)
        quote.write_text(original.replace(pos, '    decision="lNone"\n' + pos))
        self.check(LINUX, script=script, error=PROOF)
        # The receipt cannot carry an arbitrary capability unrelated to
        # the live arguments, even with a correct guard and its decision.
        pos = '" d" substr(input,2)'
        self.assertEqual(original.count(pos), 1)
        quote.write_text(original.replace(pos, '" dId"'))
        self.check(LINUX, script=script, error=PROOF)
        quote.write_text(original)
        self.check(LINUX, script=script)

    def test_publisher(self):
        # Fail in the actual normal build, before it can use its first tool.
        src = self.work / CHECK.parent.parent
        script = src / 'build.sh'
        proofs = src / 'machine'
        shutil.copytree(CHECK.parent, proofs)
        # Exercise the entire normal publisher, including the real first
        # machine check for the re-pinned negative control.
        for name in ('build.sh', 'linked.sha256'):
            shutil.copyfile(CHECK.parent.parent / name, src / name)
        for member in CHECK.parent.parent.glob('Build*.form'):
            shutil.copyfile(member, src / member.name)

        model = self.stage_work_gate(src)
        access = src / 'access'
        shutil.copytree(CHECK.parent.parent / 'access', access)
        for line in (access / 'inputs.sha256').read_text().splitlines():
            item = Path(line.split()[1])
            (self.work / item).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(item, self.work / item)
        adapters = src / 'fip'
        adapters.mkdir()
        for name in ('build.sh', 'link.sh', 'form-os.sh', 'worker.py'):
            shutil.copyfile(CHECK.parent.parent / 'fip' / name, adapters / name)
        # The ordinary publication path inventories the FIP inputs as well
        # as checking the pinned adapters and model evidence.
        for pattern in ('*.form', '*.awk'):
            for item in (CHECK.parent.parent / 'fip').glob(pattern):
                shutil.copyfile(item, adapters / item.name)
        work_law = self.work / 'FormLang/SystemWork.form'
        printer = Path('scripts/kprint/inputs.sha256')
        launcher = Path('scripts/kernel/tenant/launcher.sha256')
        for item in [printer, launcher, launcher.with_suffix('.sh'),
                     *(Path(line.split()[1]) for listing in (printer, launcher)
                       for line in listing.read_text().splitlines())]:
            target = self.work / item
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(item, target)
        shutil.copy2('form', self.work / 'form')
        shutil.copytree('bootstrap', self.work / 'bootstrap', dirs_exist_ok=True)
        prior = self.work / KERNEL
        prior.parent.mkdir(parents=True)
        prior.write_bytes(b'prior build')

        def reject(message):
            p = subprocess.run(['bash', script, 'form-kernel'], cwd=self.work,
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertNotEqual(p.returncode, 0, p.stdout)
            self.assertIn(message, p.stdout)
            self.assertEqual(prior.read_bytes(), b'prior build')
            self.assertEqual(list(prior.parent.iterdir()), [prior])

        def digest():
            items = [*sorted(proofs.glob('*.form')), *sorted(proofs.glob('*.awk')), proofs / 'check.sh']
            lines = (hashlib.sha256(f.read_bytes()).hexdigest() + '  ' + f.name + '\n' for f in items)
            return hashlib.sha256(''.join(lines).encode()).hexdigest()

        # The pin must authenticate ./form, not another matching file.
        # Check both supported serializations before the first invocation.
        manifest = self.work / 'bootstrap/form.sha256'
        original = manifest.read_bytes()
        host = hashlib.sha256((self.work / 'form').read_bytes()).hexdigest()
        other = hashlib.sha256(script.read_bytes()).hexdigest()
        for text in (other + '  scripts/kernel/build.sh', other, host + '  form\n' + other + '  scripts/kernel/build.sh'):
            manifest.write_text(text + '\n')
            reject('missing or mismatched form digest')

        manifest.write_bytes(original)
        worker = adapters / 'worker.py'
        approved = worker.read_bytes()
        worker.write_bytes(approved.replace(b"'--kvm'", b"'--pair'"))
        reject('missing or changed native OS adapters')
        worker.write_bytes(approved)
        inventory = src / 'linked.sha256'
        links = inventory.read_bytes()
        inventory.unlink()
        reject('missing or invalid source inventory')
        inventory.write_bytes(links)
        for name in ('solo-cuts.awk', 'SoloSelect.form', 'SoloOption.form', 'SoloRoute.form',
                     'SoloBoot.form', 'SoloBootPolicy.form', 'SoloJoin.form', 'SoloPipe.form',
                     'OctetStoreBits.form', 'OctetStoreAdd.form', 'OctetStore.form', 'OctetStoreCheck.form',
                     'OctetLayoutRaw.form',
                     'OctetGrant.form', 'OctetFrame.form', 'OctetHost.form', 'OctetFeed.form',
                     'OctetPipe.form', 'solo-sites.awk'):
            proof = src / 'tenant' / name
            data = proof.read_bytes()
            proof.unlink()
            reject('missing or changed launcher evidence')
            proof.write_bytes(data + b'# changed\n')
            reject('missing or changed launcher evidence')
            proof.write_bytes(data)
        profile = src / 'tenant/BanksProfile.form'
        reviewed = profile.read_bytes()
        profile.unlink()
        reject('missing or changed launcher evidence')
        self.assertIn(b'law PolicyPageChecked : PolicyPageLaw', reviewed)
        profile.write_bytes(reviewed.replace(b'law PolicyPageChecked : PolicyPageLaw', b''))
        reject('missing or changed launcher evidence')
        profile.write_bytes(reviewed)

        for item in (model, work_law, src / 'Work.awk', src / 'check-work.sh',
                     src / 'check-builder.sh', src / 'BuildEncoding.form',
                     src / 'BuildABI.form',
                     src / 'Templates.awk', src / 'LinuxRows.awk', src / 'LinuxSites.awk',
                     src / 'check-linux-events.sh', src / 'QuoteModel.awk',
                     src / 'Recipes.awk', src / 'Coverage.awk', src / 'check-recipes.sh',
                     src / 'recipes/RecipeMemory.form', self.work / 'bootstrap/host.txt',
                     self.work / 'FormLang/SystemDerivation.form',
                     self.work / 'FormLang/SystemEncoder.form',
                     self.work / 'FormLang/SystemFieldJoin.form',
                     self.work / 'FormLang/SystemAssembly.form',
                     self.work / 'FormLang/SystemRunner.form',
                     self.work / 'FormLang/SystemLowImage.form',
                     self.work / 'FormLang/SystemEncoding.form',
                     self.work / 'FormLang/ModelIndex.form'):
            before = item.read_bytes()
            item.write_bytes(before + b'# changed\n')
            reject('missing or changed work evidence')
            item.write_bytes(before)
        for item in (access / 'AccessInstalled.form', access / 'AccessLive.form',
                     access / 'Induction.awk', access / 'Prelude.awk', access / 'AccessInvariant.form',
                     access / 'AccessTicket.form', access / 'AccessFutex.form', access / 'AccessShutdown.form',
                     access / 'AccessInduction.form', access / 'AccessProtocol.form', access / 'AccessDrop.form',
                     access / 'AccessBorrow.form', access / 'AccessLease.form',
                     access / 'AccessLoanRam.form', access / 'AccessLoanSpan.form',
                     src / 'LoanSafety.form', src / 'PairLoanFlow.form', src / 'FutexFlow.form',
                     self.work / 'FormLang/Lease.form', self.work / 'FormLang/SystemInvariant.form',
                     self.work / 'FormLang/Invariant.form', self.work / 'FormLang/Capability.form',
                     self.work / 'FormLang/CapabilityRules.form',
                     access / 'AccessClients.form', access / 'AccessCall.form', src / 'PlatformFlow.form',
                     access / 'Install.awk', access / 'inputs.sha256', access / 'check.sh',
                     access / 'SweepMachine.form', access / 'SweepDelivery.form',
                     access / 'SweepSite.form', access / 'SweepLink.awk',
                     access / 'CursorRecord.form', access / 'CursorService.form', src / 'HandoffFlow.form',
                     self.work / 'FormLang/BitVec.form', src / 'Pages.form', src / 'FaultFlow.form'):
            before = item.read_bytes()
            item.unlink()
            reject('missing or changed access evidence')
            item.write_bytes(before + b'# changed\n')
            reject('missing or changed access evidence')
            item.write_bytes(before)
        # ScheduleFlow and Words have additional consumers, but the launcher
        # checks its own copy of the input manifest first.
        flow = src / 'ScheduleFlow.form'
        flow_source = flow.read_bytes()
        flow.unlink()
        reject('missing or changed launcher evidence')
        flow.write_bytes(flow_source)
        for item in (self.work / launcher, self.work / launcher.with_suffix('.sh'), src / 'Words.form',
                     flow, src / 'TaskFlow.form', src / 'tenant/quote-launcher.sh', src / 'tenant/BanksProfile.form',
                     src / 'HostFork.form', src / 'RunOptions.form', src / 'tenant/BankQuantum.form',
                     src / 'tenant/BankImage.form', src / 'tenant/bank-quote.awk'):
            before = item.read_bytes()
            item.write_bytes(before + b'# stale\n')
            reject('missing or changed launcher evidence')
            item.write_bytes(before)
        for item in adapters.glob('*.sh'):
            before = item.read_bytes()
            item.write_bytes(before + b'# changed\n')
            reject('missing or changed native OS adapters')
            item.write_bytes(before)
        for item in (self.work / printer, self.work / 'FormLang/KPrintTrace.form',
                     self.work / 'scripts/kprint/quote.awk', self.work / 'scripts/kprint/sites.txt',
                     self.work / 'scripts/kprint/Resident.form'):
            before = item.read_bytes()
            item.unlink()
            reject('missing or changed print evidence')
            item.write_bytes(before + b'# changed\n')
            reject('missing or changed print evidence')
            item.write_bytes(before)
        # A successful repin alone must not substitute for execution of
        # the Form proof. Run the real preflight with both updated seals.
        def repin_work(item, old, new, diagnostic):
            before = item.read_text()
            self.assertEqual(before.count(old), 1)
            gate = model.read_text()
            publisher = script.read_text()
            inputs = gate.split('inputs() (', 1)[1].split('\n)', 1)[0]
            files = inputs.split('sha256sum -- ', 1)[1].rsplit('| sha256sum', 1)[0]
            pin, = re.findall(r'\$\{work%% \*\} == ([0-9a-f]{64})', gate)
            gate_pin = hashlib.sha256(model.read_bytes()).hexdigest()
            self.assertEqual(publisher.count(gate_pin), 1)
            item.write_text(before.replace(old, new))
            try:
                rows = subprocess.check_output(['bash', '-c', 'sha256sum -- ' + files], cwd=self.work)
                updated = hashlib.sha256(rows).hexdigest()
                self.assertNotEqual(updated, pin)
                model.write_text(gate.replace(pin, updated))
                script.write_text(publisher.replace(gate_pin, hashlib.sha256(model.read_bytes()).hexdigest()))
                reject(diagnostic)
            finally:
                item.write_text(before)
                model.write_text(gate)
                script.write_text(publisher)

        repin_work(self.work / 'FormLang/SystemEncoder.form',
                   '(lcFixed so_A se_A)', '(lcFixed so_B se_B)',
                   'declaration lcMode failed type checking')
        repin_work(self.work / 'bootstrap/host.txt', '783 qO so_A qN', '783 qO so_D qN',
                   'declaration lrLaw783 failed type checking')
        repin_work(src / 'recipes/RecipeAlu.form', 'theorem lrLaw783 ', 'theorem unrelatedLaw ',
                   'missing or duplicate recipe law lrLaw783')
        repin_work(self.work / 'FormLang/SystemLowImage.form',
                   ':= syPermit b l (loGuard v p)', ':= syPermit b l p',
                   'declaration loRestrict failed type checking')
        # A matching executable digest alone cannot bless different
        # compiler source. This changes a live bound, not just a comment.
        emitter = self.work / 'bootstrap/procemit.form'
        body = emitter.read_text()
        selector = 'if [15016] >= 9 goto halt'
        self.assertEqual(body.count(selector), 1)
        emitter.write_text(body.replace(selector, 'if [15016] >= 8 goto halt'))
        reject('compiler differs from checked bootstrap source')
        emitter.write_text(body)
        # Change the actual linker argument, then explicitly refresh both
        # source digests in this private fixture. The plans still typecheck:
        # they pass the symbol's address. Its bytes need separate approval.
        builder = src / 'Build.form'
        policy = src / 'BuilderProfile.form'
        before, profile, publisher = builder.read_text(), policy.read_text(), script.read_text()
        linker = 'string linker "/usr/bin/ld"'
        self.assertEqual(before.count(linker), 1)
        builder.write_text(before.replace(linker, 'string linker "/usr/bin/as"'))
        try:
            stale = subprocess.run([self.work / 'form', '--check', builder], cwd=self.work,
                                   capture_output=True, text=True, timeout=60)
            self.assertEqual(stale.returncode, 1)
            observed, = re.findall(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})',
                                   stale.stderr)
            old, = re.findall(r'^module Build ([0-9a-f]{64})$', profile, re.M)
            self.assertNotEqual(observed, old)
            internal = hashlib.sha256(policy.read_bytes()).hexdigest()
            self.assertEqual(publisher.count(internal), 1)
            policy.write_text(profile.replace(old, observed))
            script.write_text(publisher.replace(internal, hashlib.sha256(policy.read_bytes()).hexdigest()))
            reject('architecture contract differs; computed SHA256:')
        finally:
            builder.write_text(before)
            policy.write_text(profile)
            script.write_text(publisher)
        pin = digest()
        law = proofs / 'EnterRows.form'
        text = law.read_text()
        law.unlink()
        for suffix in ('', '  form'):
            manifest.write_text(host + suffix + '\n')
            reject('missing or changed machine evidence')
        manifest.write_bytes(original)
        law.write_text(text.replace('x4 b55 b48 b89 be5', 'x4 b56 b48 b89 be5'))
        reject('missing or changed machine evidence')
        # Acknowledging a new hash in the fixture cannot make the wrong
        # PUSH operand prove that it saved BP.
        self.assertIn(pin, script.read_text())
        script.write_text(script.read_text().replace(pin, digest()))
        reject('declaration xFrameBody failed type checking')

    def test_stack_receipts(self):
        script = self.staged_checker()
        # Match a larger kernelStart declaration and a real SUB rsp,imm32.
        # Adding unused slots changes no other offsets, but the entire
        # call tree below this entry now exceeds the fresh-root budget.
        source = script.parent.parent / 'Supervisor.form'
        original = source.read_text()
        start = original.index('proc kernelStart mbi\n')
        at = original.index('msg = addr banner\n', start)
        extra = 94
        locals_ = ''.join('local ' + ' '.join(f'pad{i}' for i in range(k, min(k+10, extra)))
                          + '\n' for k in range(0, extra, 10))
        source.write_text(original[:at] + locals_ + original[at:])
        off, _ = locate(KERNEL, 'fk_1_kernelStart')
        data = bytearray(KERNEL.read_bytes())
        self.assertEqual(data[off:off+7], bytes.fromhex('55 48 89 e5 48 81 ec'))
        size, = struct.unpack_from('<I', data, off+7)
        struct.pack_into('<I', data, off+7, size + 8 * extra)
        candidate = self.work / KERNEL.name
        candidate.write_bytes(data)
        proxy = self.interpose(lowering=True, file='Supervisor.s', edits=[
            (f'subq ${size:3},%rsp', f'subq ${size + 8 * extra:3},%rsp')])
        self.check(candidate, kernel=True, script=script, compiler=proxy, error='price inequality')
        source.write_text(original)

        # No code changed. An incomplete or incorrect resource claim must
        # fail even when every instruction receipt is still present.
        start_pc = symbol_address(KERNEL, 'fk_1_kernelStart')
        for file, old, new, diagnostic in [
            ('Cells0001.form', 'theorem Weigh4 : ZVisit', '# omitted Weigh4 : ZVisit',
             'incomplete machine evidence: Grant22.Weigh4'),
            ('Rates.form', 'pckIdle zIdleCost := zNeed', 'pckIdle zOne := zNeed',
             'declaration zN1050116 failed type checking'),
            ('Cells0001.form', f'(zFee zP{start_pc}) zW86 zF86', f'(zFee zP{start_pc}) zW85 zF85',
             'declaration Weigh1 failed type checking'),
        ]:
            with self.subTest(claim=old):
                proxy = self.interpose(root='Grant22.form', file=file, edits=[(old, new)])
                message = PROOF if diagnostic.startswith('declaration') else diagnostic
                log = self.check(KERNEL, kernel=True, compiler=proxy, error=message)
                self.assertIn(diagnostic, log)
        execution = script.parent / 'StackExecution.form'
        stem, _ = execution.read_text().split('theorem zActivate ')
        execution.write_text(stem)
        self.check(KERNEL, kernel=True, script=script,
                   error='incomplete machine evidence: StackExecution.zActivate')

    def test_entry_receipt(self):
        # Preserve lengths and edit the source AND the ELF identically.
        # Even a correct translation of the wrong message must not
        # satisfy the independent startup postcondition.
        script = self.staged_checker()
        source = script.parent.parent / 'Supervisor.form'
        original = source.read_text()
        candidate = self.work / KERNEL.name
        for symbol, text in [('banner', 'Form Kernel: x86_64'),
                             ('setupError', 'Form Kernel: invalid boot data')]:
            with self.subTest(symbol=symbol):
                off, _ = locate(KERNEL, symbol)
                data = bytearray(KERNEL.read_bytes())
                self.assertEqual(data[off:off + len(text) + 1], text.encode() + b'\0')
                self.assertEqual(original.count(text), 1)
                altered = 'f' + text[1:]
                data[off:off + len(text)] = altered.encode()
                candidate.write_bytes(data)
                source.write_text(original.replace(text, altered))
                proxy = self.interpose(lowering=True, file='Supervisor.s', edits=[(text, altered)])
                log = self.check(candidate, kernel=True, script=script, compiler=proxy, error=PROOF)
                self.assertIn('declaration started failed type checking', log)
        source.write_text(original)
        # Keep all 16 code and 20 address proofs, but omit their final
        # application. A valid but incomplete module cannot authorize it.
        self.missing_receipt('Brought', 'verifiedStart')

    def test_boot_target(self):
        # Keep the real instruction intact. A bad destination in the
        # launch assertion itself must also be rejected, even though
        # all single-instruction and opcode checks can still succeed.
        ret, _ = locate(KERNEL, 'bootFatal')
        code = KERNEL.read_bytes()[ret - 5:ret]
        self.assertEqual(code[0], 0xe8)
        self.assertEqual(code[3:], bytes(2))
        symbols = subprocess.check_output(['nm', '-n', KERNEL], text=True).splitlines()

        def address(name):
            value, = [int(line.split()[0], 16) for line in symbols if line.endswith(' ' + name)]
            return value

        def tape(data):
            return f'(x{len(data)} ' + ' '.join(f'b{x:02x}' for x in data) + ')'

        def word(x):
            return tape(struct.pack('<Q', x))

        after = address('bootFatal')
        target = address('fk_1_kernelStart')
        claim = ('import ColdLink\n\n'
                 f'theorem arrived : CLaunched {word(after - 5)} {tape(code)} '
                 f'{word(after)} {word(target)} := cLaunch b{code[1]:02x} b{code[2]:02x}\n')
        (self.work / 'Arrive.form').write_text(claim)
        self.check_mutations([('Arrive', 'Arrive', word(target), word(target + 1), 'arrived')])

    def test_same_build(self):
        # The binder must use the very assembler inputs retained by the
        # publisher, not just the ELF and an independent recompilation.
        (self.work / 'Entry.s').write_bytes(b'old assembly\n')
        self.check(KERNEL, kernel=True, units=self.work, error='different assembler input: Entry.s')

    def test_sheet_order(self):
        # All the same declarations, even the correct conjunction, but
        # imports deliver the instruction receipts in the wrong order.
        proxy = self.interpose(root='Grant22.form', file='Bundle1.form', edits=[
            ('import Proof0001\nimport Proof0002', 'import Proof0002\nimport Proof0001')])
        self.check(KERNEL, kernel=True, compiler=proxy, error='incomplete machine evidence: Grant22.')

    def test_stale_conclusion(self):
        # Every receipt is present. The prover even approves the final
        # application, but for a tree with a duplicate and a missing sheet.
        proxy = self.interpose(root='Grant22.form', file='Bundle1.form', edits=[
            ('gTree Y1 Y2', 'gTree Y1 Y1'),
            ('bAppend Y1 Y2 Gather1 Gather2', 'bAppend Y1 Y1 Gather1 Gather1')])
        self.check(KERNEL, kernel=True, compiler=proxy, error='changed after binding: Bundle1.form')

    def test_staged_library(self):
        # Even a definitionally identical proof must not silently differ
        # from the pinned library after staging. All checker jobs succeed.
        proxy = self.interpose(root='Applied.form', file='LiveEnd.form', edits=[
            ('deliver assembled BLLive', '(deliver assembled) BLLive')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error='machine library changed while checking: LiveEnd.form')

    def test_physical_receipts(self):
        # All unrelocated instructions, grades and code witnesses still
        # check, but one panel has no corresponding relocation proof.
        proxy = self.interpose(root='Grant22.form', file='Proof0001.form', edits=[
            ('theorem qT1 :', '# omitted qT1 :')])
        self.check(KERNEL, kernel=True, compiler=proxy, error='incomplete machine evidence: Grant22.qT1')

        # Reverse the two live CALLs in just the order claim. The shared
        # LinkedPrefix declaration and the checked proof term are unchanged.
        proxy = self.interpose(root='Grant22.form', file='Sort0001.form', edits=[
            ('RXOrders Y1 (rC (rC blCalls ',
             'RXOrders Y1 (rC (rC (rC unit2 unit1) ')])
        log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
        self.assertIn('declaration qO1 failed type checking', log)

    def test_shared_rows(self):
        # Row 4 has its own true instruction proof, but is not the first
        # priced statement in these bytes. The sector must use row 3.
        proxy = self.interpose(root='Sector0001.form', file='Runs0001.form', edits=[
            ('(rxRow Z3)', '(rxRow Z4)')])
        log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
        self.assertIn('declaration qC1 failed type checking', log)

    def test_joint_providers(self):
        # Both panels are valid; applying the stepper in the wrong order
        # must fail at the joint theorem, not at a stand-alone file check.
        for root, module, old, new, name in [
            ('Grant1', 'Unified', '    (Stepped1 Y1 Y2 ', '    (Stepped1 Y2 Y1 ', 'assembledLive'),
            ('Applied', 'LiveEnd', 'run start (chart equip)', 'run start (chart start)', 'linkedExecution'),
            ('Grant2', 'LiveOffers', 'assemble IFile IXProgram entryOpened Stepped1',
             'assemble IFile IXProgram Stepped1 entryOpened', 'blDelivered'),
            ('Applied', 'Applied', 'linkedExecution give1 give2 ', 'linkedExecution give2 give1 ', 'installedExecution'),
        ]:
            with self.subTest(root=module):
                proxy = self.interpose(root=root + '.form', file=module + '.form', edits=[(old, new)])
                log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
                self.assertIn(f'declaration {name} failed type checking', log)

    def test_format_specialization(self):
        # This variant checks on its own and through the first five calls.
        # The sixth produces an implication, not FJResult djGrammar fjDevice.
        proxy = self.interpose(root='RecheckSource.form', file='BindPackage.form', control=True,
                               edits=[('FJReady format -> FJResult guide format',
                                       'FJReady format -> Prop -> FJResult guide format'),
                                      ('(transport : FJReady format)',
                                       '(transport : FJReady format) (other : Prop)')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked boCompose by term', (self.work / 'control').read_text().splitlines())

    def test_publication_specialization(self):
        # The first four checks still succeed. Even the arguments of
        # the fifth application have the right types. Its new result,
        # however, is an implication rather than BOResult djGrammar.
        proxy = self.interpose(root='RecheckSource.form', file='BindPackage.form', control=True,
                               edits=[('DJReady guide -> BOResult guide',
                                       'DJReady guide -> Prop -> BOResult guide'),
                                      ('(pair : DJReady guide)',
                                       '(pair : DJReady guide) (other : Prop)')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked boCompose by term', (self.work / 'control').read_text().splitlines())

    def test_expansion_conclusion(self):
        # All three prior applications still pass. The substituted
        # implication is convertible, but not the required exact spine.
        # The signature is in the receipt, but its final application to
        # fySweep is checked in the closure that imports that signature.
        proxy = self.interpose(root='RecheckReceipt.form', file='BindMacroReceipt.form',
                               control='BindMacroClosure.form',
                               edits=[('DTComplete -> DIActual -> DIComplete',
                                       'DTComplete -> DIActual -> ((fun (T : Prop) => T) DIComplete)')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked diClose by term', (self.work / 'control').read_text().splitlines())

    def test_grammar_conclusion(self):
        # Every individual term checks. The final syntax application
        # must nevertheless have the promised exact conclusion.
        proxy = self.interpose(root='RecheckTerms.form', file='BindTermReceipt.form', control=True,
                               edits=[('DTProject -> DDBound -> DTComplete',
                                       'DTProject -> DDBound -> ((fun (T : Prop) => T) DTComplete)')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked dtClose by term', (self.work / 'control').read_text().splitlines())

    def test_ambiguous_global(self):
        # A second, genuinely well-typed declaration of the same name
        # in an independent job must not silently win or lose a lookup.
        start = 'def EndorsedHost : Prop :='
        proxy = self.interpose(root='RecheckHost.form', file='RecheckHost.form', control=True,
                               edits=[(start, 'def dtClose : Type := Prop\n' + start)])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked dtClose by term', (self.work / 'control').read_text().splitlines())

    def test_complete_conclusion(self):
        # The source elaborates and each provider checks. Only the exact
        # outer statement of the composed proof is wrong.
        proxy = self.interpose(root='RecheckSource.form', file='BindPackage.form', control=True,
                               edits=[('BGComplete -> BOReport -> BOEndToEnd',
                                       'BGComplete -> BOReport -> ((fun (T : Prop) => T) BOEndToEnd)')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked boCompose by term', (self.work / 'control').read_text().splitlines())

    def test_gate_operand(self):
        # Keep the gate and its application independently well typed.
        # The actual first operand, not just the result, must be exact.
        proxy = self.interpose(root='RecheckGate.form', file='BindCommonGate.form', control=True,
                               edits=[('byChecks : BYChecks :=',
                                       'byChecks : ((fun (T : Prop) => T) BYChecks) :=')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked byChecks by term', (self.work / 'control').read_text().splitlines())

    def test_joint_conclusion(self):
        # A transparent alias preserves type checking. It does not preserve
        # the promised *exact* implication. No stale pin or failed compiler
        # check should account for this refusal at the application itself.
        proxy = self.interpose(root='RecheckSource.form', file='BindComplete.form', control=True,
                               edits=[('BYChecks -> BVCollected -> BGComplete',
                                       'BYChecks -> BVCollected -> ((fun (T : Prop) => T) BGComplete)')])
        self.check(KERNEL, kernel=True, compiler=proxy,
                   error=PROOF + ' joint checker application bgCompose')
        self.assertIn('checked bgCompose by term', (self.work / 'control').read_text().splitlines())

    def test_false_success(self):
        # The old marker-only path for auxiliary jobs would not see the
        # type error. Require a proof refusal, not the later source recheck.
        proxy = self.interpose(root='Measured.form', false_success=True)
        log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF + ' Measured.form')
        self.assertIn('checked ReplayProbe by term', log)

    def test_cross_frame_definition(self):
        # Same Grant3 source, same 'give3 : BLStart' and checked markers,
        # but this invocation alone sees a different meaning of BLStart.
        # No staged inputs are edited, even temporarily. Both invocations
        # genuinely type-check. Now the original source closure disagrees
        # with the returned frame before even reaching the cross-frame join.
        (self.work / 'LiveStarted.form').write_text(
            'def BLStart : Prop := forall (P : Prop), P -> P\n'
            'theorem blStarted : BLStart := fun (P : Prop) (p : P) => p\n')
        proxy = self.interpose(root='Grant3.form', provider=True)
        self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF + ' Grant3.form')
        self.assertIn('checked give3 by term', (self.work / 'control').read_text().splitlines())
        self.assertIn('theorem give3 : BLStart := blStarted', (self.work / 'Grant3.form').read_text())

    def test_frame_kind(self):
        # Keep success, file length, every name, type and proof term.
        # A definition in place of the theorem is not an exportable proof.
        proxy = self.interpose(root='Grant22.form', wrong_kind=True)
        log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF + ' Grant22.form')
        self.assertIn('checked give22 by term', log)

    def test_provider_type(self):
        # This replacement genuinely checks, with the expected theorem
        # name, but can no longer establish a board from the live chart.
        # The shared type ascription must refuse it despite that receipt.
        proxy = self.interpose(root='Grant5.form', file='LiveMapped.form', control=True, edits=[
            ('(equip : IChart elfBootTarget -> BLBoard) : BLBoard :=\n  equip walkedEntry',
             '(board : BLBoard) : BLBoard := board')])
        log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
        self.assertIn('checked blMapped by term', (self.work / 'control').read_text().splitlines())
        self.assertIn('declaration give5 failed type checking', log)

    def check_environment(self):
        # The Binder now slices unused definitions. Exercise the independent
        # byte-for-byte postorder and transitive-closure witness on the
        # actual work tree captured before the final application mutation.
        subprocess.run([sys.executable, '-B', CHECK.parent.parent / 'test_context.py', self.work],
                       check=True)

    def test_unknown_definition(self):
        # No projecting just a name/signature and hoping the missing body
        # can be supplied later. Only complete definitions are admitted.
        script = self.staged_checker()
        source = script.parent / 'LiveDrift.form'
        original = source.read_text()
        self.assertEqual(original.count('def BPChart '), 1)
        source.write_text(original.replace('def BPChart ', 'axiom BPChart '))
        self.check(KERNEL, kernel=True, script=script,
                   error='machine input: cannot certify shared proof definitions')

    def constant_byte_cases(self):
        # Challenge each independently emitted literal in the actual file
        # copy proof. Do not assume any particular bytes in the next image.
        index = (self.work / 'LoadIndex.form').read_text()
        for name in ('ldFirst', 'ldSecond'):
            prefix, = re.findall(r'^def ' + name + r' : XTape := .*? b[0-9a-f]{2}\b', index, re.M)
            flipped = prefix[:-2] + f'{int(prefix[-2:], 16) ^ 1:02x}'
            yield 'Grant14', 'LoadIndex', prefix, flipped, 'ldConstantsCopied'

    def test_resident_application(self):
        # The last grant is not merely proof of a proposition about a fee:
        # the very first bundle supplies the book to the interpreter. A
        # mix-up with the port observer must fail in the closing application.
        proxy = self.interpose(root='Resident.form', file='Resident.form', snapshot=True,
                               edits=[('give21 give22', 'give22 give21')])
        log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
        self.assertIn('declaration auditedKernel failed type checking', log)
        self.check_environment()
        # Reuse the original generated subjects, not independently written
        # examples of a similar shape. In each case run a positive control.
        self.check_mutations([
            *self.constant_byte_cases(),
            ('Resident', 'LiveProof', 'history body batch fixed proof complete',
             'history body fixed batch proof complete', 'bpFinish'),
            ('LiveReceipt', 'LiveReceipt', 'odStatus smStatus (fpStatus fpCost) meter',
             'smStatus odStatus (fpStatus fpCost) meter', 'bpConfirm'),
            ('Grant9', 'LiveDispatch', 'body endPC tape1 tape2 paid',
             'body endPC tape2 tape1 paid', 'bpDispatch'),
            ('Grant11', 'LiveAttempt', 'boundMirrorFull) boundVoyageLaw',
             'boundMirrorFull) boundMirrorFull', 'bpLift'),
            ('Grant17', 'LivePrint', 'ldHeader ldConstants (xJoin rawText body)',
             'ldConstants ldHeader (xJoin rawText body)', 'bpPrint'),
            # Wrong target in each concrete provider. Rewriting an index
            # under the outer Church pair alone exhausts normalization;
            # that is not a refutation. Also challenge the generated
            # grant itself by dropping the stack half of the interface.
            ('Grant19', 'LivePrice', 'FPRepeat fpCost elfBootTarget',
             'FPRepeat fpCost elfBootReturn', 'bpPrice'),
            ('Grant19', 'LiveSpine', 'spPrice elfBootSite elfBootCall elfBootTarget book',
             'spPrice elfBootSite elfBootCall edgePC book', 'bpPaid'),
            ('Grant19', 'Grant19',
             'XPairP (FPRepeat fpCost elfBootTarget) (SPPrice elfBootSite elfBootCall elfBootTarget)',
             'FPRepeat fpCost elfBootTarget', 'give19'),
            ('Grant19', 'Grant19', ' := bpPaid', ' := bpPrice', 'give19'),
            ('Grant19', 'LiveSpine', 'spPrice elfBootSite elfBootCall',
             'spPrice elfBootCall elfBootSite', 'bpPaid'),
            ('Resident', 'LiveProof', 'BPBook -> BPPaid',
             'BPBook -> FPRepeat fpCost elfBootTarget', 'physicalExecution'),
            ('Grant21', 'LivePorts', 'wiredPorts rows elfBootTarget',
             'wiredPorts rows edgePC', 'bpPorts'),
        ])

    def test_image_receipts(self):
        for module, old, new, name in [
            ('Loaded', 'ldSeedCopied : RXChain ldRW ldSeed',
             'ldSeedCopied : RXChain ldRW ldHeader', 'ldSeedCopied'),
            ('Mounted', 'def strip1 : NLayout := nSite (xQ b0c',
             'def strip1 : NLayout := nSite (xQ b0d', 'expose1'),
        ]:
            with self.subTest(root=module):
                file = module + '.form'
                proxy = self.interpose(root=file, file=file, edits=[(old, new)])
                log = self.check(KERNEL, kernel=True, compiler=proxy, error=PROOF)
                self.assertIn(f'declaration {name} failed type checking', log)

    def test_kernel(self):
        log = self.check(KERNEL, kernel=True)
        self.assertRegex(log, r'Form: checked [1-9]\d+ proof arguments across Form frames')
        vectors, _ = locate(KERNEL, 'bootVectors')
        gdt, _ = locate(KERNEL, 'bootGDT')
        self.assertEqual(KERNEL.read_bytes()[vectors:vectors + 4], b'\x6a\0\x6a\0')
        after, _ = locate(KERNEL, 'bootFatal')
        self.flip(KERNEL, after - 4, error='CALL destination differs from fk_1_kernelStart')
        self.flip(KERNEL, vectors + 3)  # pushed vector number
        self.flip(KERNEL, gdt + 8 + 5)  # kernel code descriptor access byte


if __name__ == '__main__':
    unittest.main()
