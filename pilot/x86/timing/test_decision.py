import unittest

from decision import predict


class DecisionTests(unittest.TestCase):
    def test_radius_boundary_in_both_orders(self):
        # With radius 5, centers 10 ps apart have one endpoint in common.
        for gap, forward, reverse in (
            (9, 'abstain', 'abstain'),
            (10, 'abstain', 'abstain'),
            (11, 'a', 'b'),
        ):
            with self.subTest(gap=gap):
                self.assertEqual(predict(20, 20 + gap, 5), forward)
                self.assertEqual(predict(20 + gap, 20, 5), reverse)

    def test_equal_centers(self):
        self.assertEqual(predict(20, 20, 5), 'abstain')
        self.assertEqual(predict(0, 0, 0), 'abstain')

    def test_zero_radius_distinguishes_unequal_centers(self):
        self.assertEqual(predict(0, 1, 0), 'a')
        self.assertEqual(predict(1, 0, 0), 'b')

    def test_negative_inputs(self):
        for args in ((-1, 0, 0), (0, -1, 0), (0, 0, -1)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                predict(*args)


if __name__ == '__main__':
    unittest.main()
