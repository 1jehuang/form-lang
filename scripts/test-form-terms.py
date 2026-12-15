"""Byte-level controls for the explicit term syntax adapter."""
import unittest

from form_terms import Module


def frame(*pairs):
    words = [len(pairs)] + [word for pair in pairs for word in pair]
    return b''.join(word.to_bytes(8, 'little') for word in words)


class TermTests(unittest.TestCase):
    def test_identity(self):
        m = Module()
        self.assertEqual(m.frame(), bytes(8))
        name = m.add(b'def Id : forall (a : Type) (x : a), a := fun (a : Type) (x : a) => x')
        self.assertEqual(name, b'Id')
        self.assertIsInstance(m.frame(), bytes)
        self.assertEqual(m.frame(), frame(
            (0, 1), (3, 0), (1, 1), (3, 0), (1, 2), (4, 0), (4, 0),
            (0, 1), (3, 0), (1, 1), (3, 0), (1, 1), (5, 0), (5, 0), (7, 0)))

    def test_arrows_shift_outer_names(self):
        m = Module()
        name = m.add(b'theorem first : forall (p : Prop), p -> p -> p '
                     b'by term fun (p : Prop) (x : p) (y : p) => x')
        self.assertEqual(name, b'first')
        self.assertEqual(m.frame(), frame(
            (0, 0), (3, 0), (1, 1), (3, 0), (1, 2), (3, 0), (1, 3), (4, 0), (4, 0), (4, 0),
            (0, 0), (3, 0), (1, 1), (3, 0), (1, 2), (3, 0), (1, 2), (5, 0), (5, 0), (5, 0), (8, 0)))

    def test_global_order_and_application(self):
        m = Module()
        m.add(b'def U : Type1 := Type')
        m.add(b'theorem h : Prop by term U')  # Well scoped, not type checked here.
        m.add(b'def use_h : U := U h (h U)')
        self.assertEqual(m.frame(), frame(
            (0, 2), (0, 1), (7, 0), (0, 0), (2, 1), (8, 0),
            (2, 1), (2, 1), (2, 2), (6, 0), (2, 2), (2, 1), (6, 0), (6, 0), (7, 0)))

    def test_shadowing_and_unreduced_redex(self):
        m = Module()
        m.add(b'def x : Type := Prop')
        m.add(b'def f : x := (fun (x : x) (x : x) => x) x')
        self.assertEqual(m.frame(), frame(
            (0, 1), (0, 0), (7, 0), (2, 1), (2, 1), (3, 0), (1, 1), (3, 0),
            (1, 1), (5, 0), (5, 0), (2, 1), (6, 0), (7, 0)))

    def test_sorts(self):
        sorts = [b'Prop', b'Type'] + [b'Type%d' % i for i in range(1, 31)]
        for ordinal, sort in enumerate(sorts):
            m = Module()
            m.add(b'def s : Type30 := ' + sort)
            self.assertEqual(m.frame(), frame((0, 31), (0, ordinal), (7, 0)))

    def test_rejection_is_atomic(self):
        m = Module()
        m.add(b'def p : Type := Prop')
        before = m.frame()
        for line in (
            b'', b'def p : Type := Prop', b'theorem p : Type by term Prop',
            b'def forall : Type := p', b'def Type : Type := p', b'def 3 : Type := p',
            b'def bad : Type0 := p', b'def bad : Type31 := p', b'def bad : Type01 := p',
            b'def bad : bad := p', b'def bad : Type := bad', b'theorem bad : p by term later',
            b'def bad : forall (x : x), x := p', b'def bad : forall (x : Type), x := x',
            b'def bad : Type := (fun (x : Type) => x) x', b'def bad : p -> x := p',
            b'def bad : Type := fun (Prop : Type) => p', b'def bad : forall, p := p',
            b'def bad : p := fun (x : p), x', b'def bad : p := fun x => x',
            b'def bad : p := (p', b'def bad : p := p)', b'def bad : p := p(p)',
            b'def bad : p := p ->', b'def bad : p by term p', b'theorem bad : p := p',
            b'theorem bad : p by term', b'theorem bad : p by p', b'def bad : p := p\x00',
            b'def bad : p := p\np', b'def bad : p := p\xff', b'def bad : p := p := p',
        ):
            with self.subTest(line=line):
                with self.assertRaises(ValueError):
                    m.add(line)
                self.assertEqual(m.frame(), before)
        self.assertEqual(m.add(b'def bad : p := p'), b'bad')

    def test_depth_limit(self):
        for nested in (
            lambda n: b'(' * n + b'Prop' + b')' * n,
            lambda n: b'Prop -> ' * n + b'Prop',
            lambda n: b'Prop' + b' Prop' * n,
            lambda n: b'fun ' + b'(x : Type) ' * n + b'=> x',
        ):
            Module().add(b'def ok : Type := ' + nested(128))
            with self.assertRaisesRegex(ValueError, 'too deep'):
                Module().add(b'def bad : Type := ' + nested(129))

    def test_pair_limit(self):
        m = Module()
        line = b'def d%d : Type -> Type :=' + b' Prop' * 126  # 4 + 251 + 1 pairs.
        for i in range(511):
            m.add(line % i)
        with self.assertRaisesRegex(ValueError, 'instructions'):
            m.add(line % 511 + b' Prop')
        m.add(line % 511)
        self.assertEqual(m.frame()[:8], (131072).to_bytes(8, 'little'))
        self.assertEqual(len(m.frame()), 8 + 16 * 131072)
        with self.assertRaisesRegex(ValueError, 'instructions'):
            m.add(b'def more : Type := Prop')

    def test_global_limit(self):
        m = Module()
        for i in range(16384):
            m.add(b'def d%d : Type := Prop' % i)
        with self.assertRaisesRegex(ValueError, 'declarations'):
            m.add(b'def more : Type := Prop')


if __name__ == '__main__':
    unittest.main()
