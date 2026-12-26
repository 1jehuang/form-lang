import unittest

if __package__:
    from .persist_rows import check
else:
    from persist_rows import check


A = b"/persist/a-1"
B = b"/persist/.B_2"
MAX = 2**64 - 1


def words(*values):
    return b"".join(v.to_bytes(8, "little") for v in values)


def row(path=A, data=b"old", mode=0o100644, ns=999999999, ns2=0):
    return words(len(path), mode, len(data), MAX, ns, 42, ns2) + path + data


def snapshot(*rows):
    return words(0x31564D524F46) + b"".join(rows) + bytes(56)


class Receipt(unittest.TestCase):
    def test_epochs(self):
        check(snapshot(), {})
        check(snapshot(row()), {A: b"old"})
        files = {A: b"new\0", B: b""}
        rows = [row(k, v) for k, v in files.items()]
        check(snapshot(*rows), files)
        check(snapshot(*reversed(rows)), files)
        for bad in [[], rows[:1], rows * 2, [row(), rows[1]], rows + [row(b"/persist/x")]]:
            self.assertRaises(ValueError, check, snapshot(*bad), files)
        self.assertRaises(ValueError, check, snapshot(row()), {})

    def test_shape(self):
        for mode in (0o100600, 0o40755, 0o120644, 0o100644 + 2**32):
            self.assertRaises(ValueError, check, snapshot(row(mode=mode)), {A: b"old"})
        for bad in (row(ns=10**9), row(ns2=10**9)):
            self.assertRaises(ValueError, check, snapshot(bad), {A: b"old"})
        for name in (b"", b".", b"..", b"x/y", b"x\0", b"x\n", b"\xff", b"x" * 4087):
            path = b"/persist/" + name
            self.assertRaises(ValueError, check, snapshot(row(path)), {path: b"old"})

    def test_framing(self):
        body = snapshot(row())
        for i in range(len(body)):
            self.assertRaises(ValueError, check, body[:i], {A: b"old"})
        for i in [0, 7, 8, 24, *range(len(body) - 56, len(body))]:
            corrupt = body[:i] + b"\xff" + body[i+1:]
            self.assertRaises(ValueError, check, corrupt, {A: b"old"})
        self.assertRaises(ValueError, check, body + b"\0", {A: b"old"})
        for i in (8, 24):
            self.assertRaises(ValueError, check, body[:i] + words(MAX) + body[i+8:], {A: b"old"})

    def test_cap(self):
        data = bytes(2**22 - len(snapshot(row(data=b""))))
        check(snapshot(row(data=data)), {A: data})
        data += b"x"
        self.assertRaises(ValueError, check, snapshot(row(data=data)), {A: data})


if __name__ == "__main__":
    unittest.main()
