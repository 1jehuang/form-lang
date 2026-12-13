"""Upper bounds on saved text transitions from per-batch prefix/suffix tries."""
from pathlib import Path
import sys


def plan(words):
    # Mirror the hybrid driver's planner, including its widest-tie rule.
    n = len(words)
    cost, widths = [0]*n, [0]*n
    tail = 0
    for i in reversed(range(n-1)):
        tail += len(words[i+1])
        candidates = []
        for k in range(1, min(16, n-i-1)+1):
            longest = len(words[i+k-1])
            if (k > 4 and longest > 32) or (k > 8 and longest > 16):
                break
            candidates.append((tail*((longest+63)//64)+cost[i+k], -k))
        cost[i], neg_width = min(candidates)
        widths[i] = -neg_width
    i = 0
    while i+1 < n:
        width = widths[i]
        yield words[i:i+width], words[i+1:]
        i += width


def edges(texts):
    prev = b''
    count = 0
    for text in sorted(texts):
        common = next((i for i, (a,b) in enumerate(zip(prev,text)) if a != b), min(len(prev),len(text)))
        count += len(text)-common
        prev = text
    return count


def measure(words):
    words = sorted((w for w in words if len(set(w)) > 1), key=len)
    full = prefix = suffix = folded = 0
    for patterns, texts in plan(words):
        blocks = (len(patterns[-1])+63)//64
        full += blocks*sum(map(len,texts))
        prefix += blocks*edges(texts)
        suffix += blocks*edges([t[::-1] for t in texts])
        # Bytes absent from every pattern in the batch share an equality
        # mask of zero in every block. They can share a trie edge too.
        alphabet = set(b''.join(patterns))
        missing = next((v for v in range(256) if v not in alphabet), 0)
        table = bytes(v if v in alphabet else missing for v in range(256))
        canonical = [t.translate(table) for t in texts]
        folded += blocks*min(edges(canonical), edges([t[::-1] for t in canonical]))
    return full, prefix, suffix, folded


if __name__ == '__main__':
    for path in sys.argv[1:]:
        print(Path(path).name, 'full/prefix/suffix/best folded:', *measure(Path(path).read_bytes().split()))
