"""Exact minimum text sweeps for nine words sharing at most three profiles."""
from itertools import combinations
from functools import lru_cache

N = 9
EDGES = list(combinations(range(N), 2))
ALL = (1 << len(EDGES))-1


def solve(profiles):
    # A text may be in its own profile; the diagonal then wastes a lane.
    masks = [sum(1 << k for k,(i,j) in enumerate(EDGES)
                 if (i == t and j in p) or (j == t and i in p))
             for p in profiles for t in range(N)]
    options = [[i for i,m in enumerate(masks) if m >> k & 1] for k in range(len(EDGES))]
    if not all(options):
        return None
    order = sorted(range(len(options)),key=lambda k: len(options[k]))

    @lru_cache(None)
    def best(todo):
        if not todo:
            return ()
        k = next(k for k in order if todo >> k & 1)
        return min(((i,)+best(todo & ~masks[i]) for i in options[k]),key=len)
    answer = best(ALL)
    return [tuple(i % N for i in answer if i//N == p) for p in range(len(profiles))]


def search(count):
    # Relabel words to put the first profile in positions 0..3. A smaller
    # profile can be extended to four words at no extra sweep cost.
    profiles = list(combinations(range(N),4))
    seen = set()
    results = []
    for rest in combinations(profiles[1:],count-1):
        ps = (profiles[0],)+rest
        key = tuple(sorted(sum(1 << j for j,p in enumerate(ps) if i in p) for i in range(N)))
        if key in seen:
            continue
        seen.add(key)
        texts = solve(ps)
        if texts is not None:
            results.append((sum(map(len,texts)),ps,texts))
    print(count, 'profiles:',len(seen),'classes;',len(results),'feasible')
    return sorted(results)


if __name__ == '__main__':
    for n in (2,3):
        for candidate in search(n)[:4]:
            print(candidate)
