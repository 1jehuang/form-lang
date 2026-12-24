"""Exercise the link gate without invoking the shared kernel build."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unittest

CHECK = Path(__file__).resolve().with_name('check-work.sh')
ASM = '''
.text
.global _start, fk_1_bump, fk_1_count
_start: nop
fk_1_bump: ret
fk_1_count:
 push %rbp
 mov %rsp,%rbp
 sub $16,%rsp
 mov %rdi,-8(%rbp)
loop:
 mov -8(%rbp),%rax
 mov $10,%rcx
 cmp %rcx,%rax
 jae done
 mov -8(%rbp),%rdi
 call fk_1_bump
 mov %rax,-8(%rbp)
 jmp loop
done:
 mov -8(%rbp),%rax
 leave
 ret
'''
DIGEST = sha256(b'.text\nfk_1_bump:\nret\n').hexdigest()
REPORT = f'''full closure
machine module=1 sha256={DIGEST} effects=t
raw bump module=1 pc=0
work count instructions=symbolic local_frame_bytes=16 stack_bytes=symbolic
row 0 instructions=4 next=1 ops=xQzU effects=pisw
row 1 instructions=0 next=2 ops=- effects=-
row 2 instructions=4 next=3 branch=5 ops=kcDN effects=riiq
row 3 instructions=3 call=bump next=4 ops=SCm effects=rcw
row 4 instructions=1 branch=1 ops=H effects=j
row 5 instructions=0 next=6 ops=- effects=-
row 6 instructions=3 ops=kOy effects=rlt
'''


class Work(unittest.TestCase):
    def test_composed(self):
        root = CHECK.parents[2]
        example = root / 'examples/flow/composed'
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            model = (example / 'Model.form').read_bytes()
            (work / 'Model.form').write_bytes(model)
            source = work / 'Composed.form'
            source.write_bytes((example / source.name).read_bytes())
            args = ['--architecture', f'2:{sha256(model).hexdigest()} Composed', source]
            compiler = root / 'form'
            asm = work / 'composed.s'
            subprocess.run([compiler, '--assembly', *args, asm], cwd=d, check=True,
                           stdout=subprocess.PIPE)
            text = subprocess.check_output([compiler, '--cost', *args], cwd=d, text=True)
            # A single-module report also appends a source listing. The kernel
            # link gate takes just the closure graph, as for a multi-module build.
            text, marker, _ = text.partition('local instructions per visit:\n')
            self.assertTrue(marker)
            subprocess.run(['as', '--64', '-o', 'composed.o', asm], cwd=d, check=True)
            subprocess.run(['ld', '-e', 'count', '-o', 'kernel', 'composed.o'], cwd=d, check=True)
            report = work / 'report'

            def check(content, valid):
                report.write_text(content)
                result = subprocess.run(['bash', CHECK, work / 'kernel', report], cwd=d,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode == 0, valid, result.stderr)

                return result.stderr

            check(text, True)
            # Change only the summary, keeping the linked image and every row fixed.
            for old, new in [('11+19*k', '10+19*k'), ('11+19*k', '11+18*k'),
                             ('stack_bytes=64', 'stack_bytes=48'),
                             ('repeat=2:next', 'repeat=2:branch'),
                             (' repeat=2:next', ''),
                             ('work bump instructions=11 ', 'work bump instructions=10 '),
                             ('stack_bytes=32', 'stack_bytes=16')]:
                with self.subTest(old=old, new=new):
                    self.assertEqual(text.count(old), 1)
                    error = check(text.replace(old, new), False)
                    if 'repeat=' not in old:
                        self.assertRegex(error, r'declaration kernel(Bill|Stack)_\w+ failed type checking')
            check(text, True)

    def test_sheets(self):
        # More than 128 KiB of Form terms, sharing proof nodes across
        # sheets. A missing receipt or a wrong bound on either sheet fails.
        names = [f'leaf{i:04d}' for i in range(1152)]
        asm = ''.join(f'.globl fk_0_{n}\nfk_0_{n}:\n'
                      ' push %rbp\n mov %rsp,%rbp\n sub $16,%rsp\n mov $0,%rax\n leave\n ret\n'
                      for n in names)
        report = ''.join(f'work {n} instructions=6 local_frame_bytes=16 stack_bytes=32\n'
                         'row 0 instructions=3 next=1 ops=xQz effects=pis\n'
                         'row 1 instructions=3 ops=lOy effects=ilt\n' for n in names)
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            subprocess.run(['as', '--64', '-o', 'leaves.o'], input=asm, text=True,
                           cwd=d, check=True)
            subprocess.run(['ld', '-e', 'fk_0_' + names[0], '-o', 'leaves', 'leaves.o'],
                           cwd=d, check=True)

            def check(text):
                (work / 'graph').write_text(text)
                return subprocess.run(['bash', CHECK, work / 'leaves', work / 'graph'],
                                      cwd=d, capture_output=True, text=True)

            ok = check(report)
            self.assertEqual(ok.returncode, 0, ok.stderr)
            self.assertIn(f'{len(names)} instruction and {len(names)} stack proofs', ok.stdout)
            for name in [names[0], names[-1]]:
                with self.subTest(name=name):
                    wrong = report.replace(name + ' instructions=6', name + ' instructions=5')
                    bad = check(wrong)
                    self.assertNotEqual(bad.returncode, 0)
                    self.assertIn(f'kernelBill_{name} failed type checking', bad.stderr)
            self.assertNotEqual(check(report[:report.index('work ' + names[-1])]).returncode, 0)

    def test_link(self):
        with tempfile.TemporaryDirectory() as d:
            report = Path(d) / 'report'

            def link(code):
                subprocess.run(['as', '--64', '-o', 'fixture.o'], input=code,
                               cwd=d, text=True, check=True)
                subprocess.run(['ld', '-o', 'kernel', 'fixture.o'], cwd=d, check=True)
                subprocess.run(['objcopy', '-O', 'elf32-i386', 'kernel', 'wrapped'],
                               cwd=d, check=True)

            def check(text, valid=False, image='wrapped'):
                report.write_text(text)
                result = subprocess.run(['bash', CHECK, image, report], cwd=d,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode == 0, valid, result.stderr)

            link(ASM)
            check(REPORT, True, 'kernel')
            check(REPORT, True)
            for old, new in [('3 call=', '4 call='), ('call=bump', 'call=count'),
                             ('ops=kcDN', 'ops=kcAN'), ('ops=kcDN', 'ops=kcDI'),
                             ('ops=kcDN', 'ops=kcN'), (' ops=SCm', ''),
                             ('ops=SCm', 'ops=VCm'), ('ops=xQzU', 'ops=xQzX'),
                             ('ops=H effects=j', 'effects=j ops=H'), (' ops=-', ''),
                             ('effects=riiq', 'effects=rviq'), ('effects=rcw', 'effects=wcr'),
                             ('effects=pisw', 'effects=pis8'), ('effects=rlt', 'effects=-'),
                             (' effects=rcw', ''), ('effects=-', 'effects=i'),
                             ('pc=0', 'pc=1'), ('module=1 pc=', 'module=2 pc='),
                             ('effects=t', 'effects=-'), (DIGEST, DIGEST.upper()),
                             ('branch=1', 'branch=5'), ('branch=5', 'branch=1'),
                             ('next=3 ', ''), ('bytes=16', 'bytes=32'),
                             ('raw bump module=1 pc=0', ''), ('raw', 'external'),
                             ('row 6 instructions=3', ''), ('row 5', 'row 4')]:
                with self.subTest(old=old):
                    self.assertIn(old, REPORT)
                    check(REPORT.replace(old, new))
            check(REPORT + REPORT.partition('\n')[2])
            for old, new in [('jae done', 'jae loop'), ('call fk_1_bump', 'call _start'),
                             ('cmp %rcx,%rax', 'div %rcx'),
                             ('cmp %rcx,%rax', 'add %rcx,%rax'),
                             ('jae done', 'je done'), ('cmp %rcx,%rax', ''),
                             ('mov -8(%rbp),%rdi', 'mov -8(%rbp),%rsi'),
                             ('mov %rdi,-8(%rbp)', 'mov %rdi,-16(%rbp)'),
                             ('mov $10,%rcx', 'mov -8(%rbp),%rcx'),
                             ('cmp %rcx,%rax', 'cmp -8(%rbp),%rax'),
                             ('leave\n ret', 'leave\n nop'), ('jmp loop', 'jmp done')]:
                with self.subTest(old=old):
                    self.assertEqual(ASM.count(old), 1)
                    link(ASM.replace(old, new))
                    check(REPORT)
            link(ASM)
            check(REPORT, True)


if __name__ == '__main__':
    unittest.main()
