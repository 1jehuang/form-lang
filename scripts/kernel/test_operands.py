"""Standalone byte decoder regressions. Tags deliberately left to Form."""
from pathlib import Path
import subprocess
import unittest


def model(rows):
    pc = 0x1000
    sites = []
    for i, row in enumerate(rows.splitlines()):
        op, x, data = row.split()
        sites.append(f'site {i} {pc:x} {op} i {x} 64 {data} example {i}\n')
        pc += len(bytes.fromhex(data))
    return (f'form-model 1 {"a"*64} {"b"*64}\n'
            f'text 1000 {pc-0x1000} 0 {len(sites)}\n' + ''.join(sites))


class Operands(unittest.TestCase):
    def check(self, text, valid):
        result = subprocess.run(['awk', '-f', Path(__file__).with_name('Operands.awk')],
                                input=text, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0 if valid else 1, result.stderr or text)

    def test_alphabet(self):
        # Relative branches target their own site. Test each opcode in isolation.
        encodings = '''A 0 4801c8
B 0 4821c8
C 0 e8fbffffff
D 0 4839c8
E 0 480f42c2
F 0 48f7f1
G 0 480fafc1
H 0 ebfe
I 0 74fe
J 0 75fe
K 0 72fe
L 0 77fe
M 0 76fe
N 0 73fe
O 0 c9
P 1000 488d05f9ffffff
Q 0 4889e5
R 0 4889d0
S 8 488b7df8
T 1 48c7c701000000
U 8 48897df8
V 10 488b75f0
W 1 48c7c601000000
X 10 488975f0
Y 18 488b55e8
Z 1 48c7c201000000
a 18 488955e8
b 20 488b4de0
c 1 48c7c101000000
d 20 48894de0
e 28 4c8b45d8
f 1 49c7c001000000
g 28 4c8945d8
h 30 4c8b4dd0
i 1 49c7c101000000
j 30 4c894dd0
k 38 488b45c8
l 1 48c7c001000000
m 38 488945c8
n ffffffffffffffff 480fb640ff
o ffffffff80000000 480fb78000000080
p 0 8b00
q 0 488b00
r 0 8808
s 0 668908
t 0 8908
u 0 488908
v 0 90
w 0 4809c8
x 0 55
y 0 c3
z 40 4883ec40
0 0 4829c8
1 0 48d3e0
2 0 48d3e8
3 0 4831c8
4 0 31d2'''
        for row in encodings.splitlines():
            with self.subTest(row=row):
                self.check(model(row), True)
                self.check(model(row + '90'), False)

    def test_mutants(self):
        good = model('H 1 eb00\nA 0 4801c8\nC 0 e8f6ffffff')
        self.check(good, True)
        for before, after in [('H i 1', 'H i 0'), ('H i 1', 'H i 3'),
                              ('eb00', 'eb01'), ('site 1', 'site 2'),
                              ('1002', '1003'), ('A i', 'B i'), ('4801c8', '4821c8')]:
            self.check(good.replace(before, after), False)
        for row in ['A 0 4801', 'U 10 48897df0', 'k 48 488b45b8',
                    'z 20 4883ec20', 'P 1001 488d05f9ffffff',
                    'n ff 480fb640ff', 'l ffffffff 48c7c0ffffffff',
                    'l 9000000000000001 48b80000000000000090']:
            self.check(model(row), False)
        self.check(model('l 9000000000000000 48b80000000000000090'), True)
        self.check(model('l ffffffffffffffff 48c7c0ffffffff'), True)
        self.check(good, True)


if __name__ == '__main__':
    unittest.main()
