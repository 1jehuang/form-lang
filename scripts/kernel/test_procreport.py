"""Proc mount identity across Linux reports, including coordinated row reversals."""
import unittest
import test_mountproc as base


class ProcReport(unittest.TestCase):
    setUp = base.MountProc.setUp
    check_mutations = base.MountProc.check_mutations

    def test_native(self):
        base.MountProc.probe(self)
        with open('/proc/self/mountinfo') as f:
            records = [line.split() for line in f if line.split()[4] == '/proc']
        self.assertTrue(any(row[row.index('-') + 1] == 'proc' for row in records))
        with open('/proc/self/mounts') as f:
            self.assertTrue(any(line.split()[1:3] == ['/proc', 'proc'] for line in f))

    def test_repinned_order(self):
        cases = []
        for root, proc in [('pfMountinfo', 'pfProcInfo'), ('pfMounts', 'pfProcMount'),
                           ('pfType', 'pfProcType')]:
            # Swap both symbols so the architecture inventory stays exact.
            code = (base.HERE / 'ProcFile.form').read_text()
            start = code.index('r = addr ' + root)
            stop = code.index('r = addr ' + proc) + len('r = addr ' + proc)
            old = code[start:stop]
            new = old.replace(root, '@').replace(proc, root).replace('@', proc)
            middle = ' (prefix (line ' if root == 'pfType' else ' (line '
            cases.append(('ProcFile', 'ProcMountChecked', old, new,
                          (root + middle + proc, proc + middle + root)))
        self.check_mutations(cases)



if __name__ == '__main__':
    unittest.main()
