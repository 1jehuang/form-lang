"""Decode `form --eval` readback of a BLL (list of lists of binary N)."""
import re


def _nat(t, i):
    bits = []
    while t[i] == '(':
        bits.append(t[i + 1] == 'n1')
        i += 2
    assert t[i] == 'nz', t[i:i + 3]
    i += 1
    for _ in bits:
        assert t[i] == ')'
        i += 1
    return sum(b << k for k, b in enumerate(bits)), i


def _spine(t, i, cons, nil, item):
    out = []
    while t[i] == '(':
        assert t[i + 1] == cons, t[i:i + 3]
        v, i = item(t, i + 2)
        out.append(v)
    assert t[i] == nil, t[i:i + 3]
    i += 1
    for _ in out:
        assert t[i] == ')'
        i += 1
    return out, i


def bll(text):
    t = re.findall(r'[()]|[A-Za-z0-9_]+', text)
    rows, i = _spine(t, 0, 'bllcons', 'bllnil',
                     lambda t, i: _spine(t, i, 'blcons', 'blnil', _nat))
    assert i == len(t)
    return rows


def bl(text):
    """Decode `form --eval` readback of a BL (flat list of binary N)."""
    t = re.findall(r'[()]|[A-Za-z0-9_]+', text)
    out, i = _spine(t, 0, 'blcons', 'blnil', _nat)
    assert i == len(t)
    return out
