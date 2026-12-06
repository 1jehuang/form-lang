import unittest
from model import AddModel
from query import query

class ScopeTests(unittest.TestCase):
    def test_two_regimes(self):
        m=AddModel(2,0.4)
        self.assertEqual([m.predict(n) for n in (1,2,4,8)], [2,1,0.5,0.4])
        with self.assertRaises(ValueError): m.predict(0)

    def test_acceptance(self):
        p={'parameters':{'serial_cycles_per_add':1,'saturated_cycles_per_add':0.3},'max_absolute_relative_error':0.05}
        r={'unit':'user_core_cycles_per_vector_add','profiles':{'0':p}}
        ask=lambda c,n,w:query(r,c,n,w)['status']
        workload='hot-register-vpaddq-ymm-120'
        self.assertEqual(ask(0,2,workload),'empirical_prediction')
        for args in [(1,2,workload),(0,13,workload),(0,2,'DRAM')]: self.assertEqual(ask(*args),'abstain')
        p['max_absolute_relative_error']=0.051
        self.assertEqual(ask(0,2,workload),'abstain')
