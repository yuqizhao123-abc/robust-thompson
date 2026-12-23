"""Construct x and y of a requested cycle type with x y = g, following §§2–5."""
import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from functools import lru_cache

if __package__:
    from . import check
else:
    import check


@lru_cache(maxsize=1)
def catalog():
    rows = json.loads(check.PATH.read_text(encoding="utf-8"))
    check.check_catalog(rows)
    return {row["id"]: row for row in rows}


def orbits(p):
    seen = [False] * len(p)
    for start, visited in enumerate(seen):
        if not visited:
            c = []
            x = start
            while not seen[x]:
                c.append(x)
                seen[x] = True
                x = p[x]
            yield c


def representative(parts):
    """Consecutive disjoint cycles, including singletons."""
    p = []
    for d in parts:
        start = len(p)
        p.extend(range(start + 1, start + d))
        p.append(start)
    return p


@dataclass
class Component:
    root: int
    fixed: bool = False
    joins: list = field(default_factory=list)  # (target cycle index, added piece)


class Plan:
    """Placeholders for independent choices, including pieces used in joins."""

    def __init__(self):
        self.names = []
        self.free = {}  # piece number -> block index s
        self.components = []
        self.absorbed = None

    def piece(self, name):
        i = len(self.names)
        self.names.append(name)
        return i

    def block(self, s):
        i = self.piece(None)
        self.free[i] = s
        return i

    def start(self, root, fixed=False):
        component = Component(root, fixed)
        self.components.append(component)
        return component

    def parts(self):
        return Counter(d for key in self.names if key is not None for d in catalog()[key]["source"])


def decompose(moved, fixed, small):
    """Lemma 7 or Proposition 8. Input 'moved' omits all fixed points."""
    plan = Plan()
    residual = []
    if small:
        residual = moved
    else:
        counts = Counter(d for d in moved if d <= 5)
        for s in range(2, 6):
            q = 6 if s in (2, 5) else 2
            groups, leftover = divmod(counts[s], q)
            for _ in range(groups):
                plan.start(plan.block(s))
            residual.extend([s] * leftover)
        long = defaultdict(list)
        for d in moved:
            if d >= 6:
                long[6 + (d - 6) % 8].append(d)
        for s, ds in long.items():
            while len(ds) >= 2:
                component = plan.start(plan.block(s))
                for i in (0, 1):
                    for _ in range((ds.pop() - s) // 8):
                        component.joins.append((i, plan.block(4)))
            residual.extend(ds)

    even = sorted(d for d in residual if d % 2 == 0)
    units = [(d,) for d in residual if d % 2] + list(zip(even[::2], even[1::2]))
    exceptional = False
    for lengths in units:
        if lengths == (2, 4) and not small:
            exceptional = True
            continue
        if len(lengths) == 1:
            name = "L11-3"
        elif lengths[0] == 2:
            name = f"L11-2-{min(lengths[1], 6)}"
        else:
            name = "L11-4-4"
        component = plan.start(plan.piece(name))
        for i, (d, a) in enumerate(zip(lengths, catalog()[name]["target"])):
            eights, twos = divmod((d - a) // 2, 4) if not small else (0, (d - a) // 2)
            for _ in range(twos):
                component.joins.append((i, plan.piece("L10-1")))
            for _ in range(eights):
                component.joins.append((i, plan.block(4)))

    if exceptional:
        # Fixed-point pieces cannot be used for absorption, so add them later.
        i = next(iter(plan.free))
        s = plan.free.pop(i)
        plan.names[i] = f"L12-{s}"
        plan.absorbed = s
    for _ in range(fixed // 8):
        plan.start(plan.block(4), fixed=True)
    return plan


def match(plan, lam):
    """Proposition 9. Fill plan.names and group the resulting source parts."""
    f = lam.count(1)
    o = sum(d > 1 and d % 2 for d in lam)
    capacities = [((d - 3 * (d % 2)) // 6 if d > 1 else 0) for d in lam]
    bmax = o + 2 * sum(capacities)
    free = []
    remaining = f
    # Put index 4 first, as in the 419-point example. Any fixed order works.
    order = [pair for pair in plan.free.items() if pair[1] == 4]
    order.extend(pair for pair in plan.free.items() if pair[1] != 4)
    for i, s in order:
        B = s * (6 if s in (2, 5) else 2)
        if remaining:
            take = min(remaining, (B + 3) // 4)
            plan.names[i] = f"L14-{s}-j{take}"
            remaining -= take
        else:
            plan.names[i] = f"L14-{s}-b{2 if s >= 6 else 0}"
            free.append((i, s))
    check.require(remaining == 0, "too few singleton choices")

    b = plan.parts()[3]
    if b < o:
        for i, s in free:
            if b >= o:
                break
            if s == 2:
                if b + 4 > bmax:
                    # At o-2, replace one 2+3 in an optimal grouping by 5.
                    plan.names[i] = "L14-2-extra"
                    b += 2  # effective count after expanding 5 to 2+3
                else:
                    plan.names[i] = "L14-2-b4"
                    b += 4
            else:
                start = 2 if s >= 6 else 0
                stop = 8 if s == 5 else 2 * (s // 3)
                delta = min(o - b, stop - start)
                plan.names[i] = f"L14-{s}-b{start + delta}"
                b += delta
    elif b > bmax:
        for i, s in free:
            if b == bmax:
                break
            if s >= 6:
                plan.names[i] = f"L14-{s}-extra"
                b -= 2
    check.require(o <= b <= bmax and (b - o) % 2 == 0, "unmatched threes")

    # Lemma 13, with the local replacements used in the two exceptional branches.
    parts = plan.parts()
    steps, fours, fives = (b - o) // 2, parts[4], parts[5]
    bins = []
    for d, cap in zip(lam, capacities):
        if d == 1:
            bins.append([1])
            continue
        use = min(steps, cap)
        steps -= use
        threes = d % 2 + 2 * use
        twos = (d - 3 * threes) // 2
        group = []
        if fives and twos and threes:
            fives -= 1
            group.append(5)
            twos -= 1
            threes -= 1
        if fours and twos >= 2:
            fours -= 1
            group.append(4)
            twos -= 2
        bins.append(group + [2] * twos + [3] * threes)
    check.require(Counter(d for group in bins for d in group) == parts, "refinement mismatch")
    return bins


def group_source(plan, lam, restored, small):
    """Restore r points, keeping the unmarked singletons separate (Corollary 5)."""
    space = lam.copy()
    if small:
        bins = [[] for _ in lam]
        i = 0
        for d in plan.parts().elements():
            while space[i] < 5:
                i += 1
            space[i] -= d
            bins[i].append(d)
        for group, remaining in zip(bins, space):
            group.extend([1] * remaining)
    else:
        i = 0
        for _ in range(restored):
            while space[i] < 5:
                i += 1
            space[i] -= 1
        bins = match(plan, space)
        for d, shorter, group in zip(lam, space, bins):
            group.extend([1] * (d - shorter))
    check.require(list(map(sum, bins)) == lam, "wrong refinement sums")
    return bins


def realize(plan, bins, restored):
    """Disjoint union, joins at existing internal points, then simultaneous merging."""
    R, F, invF = [], [], []
    marks = defaultdict(list)

    def insert(i, fixed=False):
        row = catalog()[plan.names[i]]
        offset = len(R)
        R.extend(offset + x for x in row["R"])
        F.extend(offset + x for x in row["R" if fixed else "F"])
        invF.extend([0] * row["n"])
        for x in range(offset, len(F)):
            invF[F[x]] = x
        for c in row["rcycles"]:
            if len(c) > 1:
                marks[len(c)].append(offset + c[0])
        return row, offset

    for component in plan.components:
        row, offset = insert(component.root, component.fixed)
        points = {k: offset + x for k, x in row["internal"]}
        for k, i in component.joins:
            other, start = insert(i)
            x, y = points[k], start + other["crossing"][0][2]
            # F <- (x y) F (x y), updating the inverse in constant time.
            u, v = invF[x], invF[y]
            F[u], F[v] = y, x
            invF[x], invF[y] = v, u
            a, b = F[x], F[y]
            F[x], F[y] = b, a
            invF[a], invF[b] = y, x

    for _ in range(restored):
        point = len(R)
        R.append(point)
        F.append(point)
        marks[1].append(point)
    sigma = list(range(len(R)))
    for group in bins:
        if group == [1]:
            continue
        cycle = [marks[d].pop() for d in group]
        for i, x in enumerate(cycle):
            sigma[cycle[i - 1]] = x
    return check.inverse([sigma[v] for v in R]), [sigma[v] for v in F]


def conjugate(x, y, g):
    """Relabel the product so it equals the specified permutation pointwise."""
    destinations = defaultdict(list)
    for c in orbits(g):
        destinations[len(c)].append(c)
    relabel = [None] * len(g)
    for c in orbits([x[z] for z in y]):
        target = destinations[len(c)].pop()
        for i, j in zip(c, target):
            relabel[i] = j
    X, Y = [None] * len(g), [None] * len(g)
    for i, j in enumerate(relabel):
        X[j], Y[j] = relabel[x[i]], relabel[y[i]]
    return X, Y


def solve(lam, g):
    """Return factors of cycle type lam for the even image array g."""
    check.require(check.integers(lam) and lam and min(lam) > 0, "invalid partition")
    n = sum(lam)
    check.require(n >= 4 * len(lam) + 205, "need n - 4k >= 205")
    check.permutation(g, n)
    mu = [len(c) for c in orbits(g)]
    check.require((n - len(mu)) % 2 == 0, "target must be even")
    fixed = mu.count(1)
    small = n - fixed <= 138
    restored = fixed if small else fixed % 8
    plan = decompose([d for d in mu if d > 1], fixed - restored, small)
    bins = group_source(plan, lam, restored, small)
    x, y = conjugate(*realize(plan, bins, restored), g)
    result = {"lambda": lam, "g": g, "x": x, "y": y}
    check.check_product(result, lam, g)
    return result


def partition(s):
    result = []
    for term in s.split(","):
        d, star, count = term.partition("*")
        d, count = int(d), int(count) if star else 1
        if min(d, count) < 1:
            raise ValueError("parts and multiplicities must be positive")
        result.extend([d] * count)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True, help="factor cycle type, e.g. 211,207,1")
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--target", help="product cycle type, e.g. '30*8,22*8,1*3'")
    choice.add_argument("--permutation", help="JSON file containing the exact zero-based image array")
    args = parser.parse_args()
    try:
        if args.permutation is not None:
            with open(args.permutation, encoding="utf-8") as f:
                g = json.load(f)
        else:
            g = representative(partition(args.target))
        print(json.dumps(solve(partition(args.source), g), separators=(",", ":")))
    except (ValueError, OSError) as e:
        parser.error(str(e))
