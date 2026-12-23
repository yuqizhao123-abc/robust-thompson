"""Reconstruct the finite marked realizations of Lemmas 10, 11, 12 and 14."""
import argparse
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

PATH = Path(__file__).with_name("witnesses.json")


def images(n, cycles):
    p = list(range(n))
    for c in cycles:
        for x, y in zip(c, c[1:] + c[:1]):
            p[x] = y
    return p


def orbits(p):
    unseen = set(range(len(p)))
    result = []
    while unseen:
        x = min(unseen)
        c = []
        while x in unseen:
            unseen.remove(x)
            c.append(x)
            x = p[x]
        result.append(c)
    return result


@dataclass
class Piece:
    R: list
    F: list
    M: list
    internal: tuple = ()
    crossing: Optional[int] = None

    def append(self, other, x=None):
        """Disjoint union, optionally conjugating F by (x y) as in Lemma 6."""
        n = len(self.R)
        R = self.R + [n + v for v in other.R]
        F = self.F + [n + v for v in other.F]
        M = self.M + [n + v for v in other.M]
        internal = self.internal
        if x is None:
            internal += tuple(n + v for v in other.internal)
        else:
            y = n + other.crossing
            i, j = F.index(x), F.index(y)
            F[i], F[j] = F[j], F[i]
            F[x], F[y] = F[y], F[x]
        return Piece(R, F, M, internal, self.crossing)

    def row(self, name, target, extend=False, cross=False):
        """Supply explicit cycles so proof checkers need only check local arrows."""
        def factors(p):
            data = []
            for c in orbits(p):
                for i, x in enumerate(c):
                    if x in self.M:
                        c = c[i:] + c[:i]
                        break
                data.append(c)
            return sorted(data, key=lambda c: (len(c), c[0]))

        rc, fc = factors(self.R), factors(self.F)
        product = [self.R.index(y) for y in self.F]
        pool = orbits(product)
        cycles = []
        for s in target:
            c = next(c for c in pool if len(c) == s)
            cycles.append(c)
            pool.remove(c)
        index = {x: i for i, c in enumerate(cycles) for x in c}
        internal, crossing = [], []
        if extend:
            internal = sorted([index[x], x] for x in self.internal)
        if cross:
            y = self.crossing
            crossing = [[index[y], index[self.F.index(y)], y]]
        return dict(id=name, n=len(self.R), R=self.R, F=self.F, M=sorted(self.M),
                    source=list(map(len, rc)), target=target, cycles=cycles,
                    internal=internal, crossing=crossing, rcycles=rc, fcycles=fc)


def table(n, r, f, marks, internal=(), cross=None):
    """Translate the one-based cycle notation printed in the paper."""
    def convert(cycles):
        return images(n, [[x - 1 for x in c] for c in cycles])
    return Piece(convert(r), convert(f), [x - 1 for x in marks],
                 tuple(x - 1 for x in internal), None if cross is None else cross - 1)


PAIRS = {
    1: table(2, [(1, 2)], [(1, 2)], [1], cross=2),
    2: table(4, [(1, 2, 3)], [(2, 4, 3)], [2], (1, 4), 3),
    3: table(6, [(1, 2, 3), (4, 5, 6)], [(1, 3, 5), (2, 4, 6)], [1, 4], (2, 5), 3),
    4: table(8, [(1, 2, 3, 4), (5, 6, 7, 8)], [(1, 3, 2, 5), (4, 7, 6, 8)],
             [1, 6], (3, 7), 5),
}

THREE = table(3, [(1, 2, 3)], [(1, 3, 2)], [1], (2,))
ABSORBER = table(10, [(1, 2, 3), (4, 5, 6), (7, 8), (9, 10)],
                 [(1, 7), (2, 4, 8), (3, 9, 6), (5, 10)], [3, 4, 7, 10], cross=2)


def chain(piece, lengths):
    for length in lengths:
        piece = piece.append(PAIRS[length], piece.crossing)
    return piece


def absorb(s):
    if s >= 6:
        start = PAIRS[3].append(ABSORBER, PAIRS[3].crossing)
        return chain(start, [1] * (s - 5))
    result = chain(ABSORBER, [1] * (s - 2))
    if s in (2, 5):
        pair = chain(PAIRS[1], [1] * (s - 1))
        result = result.append(pair).append(pair)
    return result


def single(s, u):
    result = Piece([0], [0], [], (0,))
    for length in [2] * u + [1] * ((s - 1 - 4 * u) // 2):
        result = result.append(PAIRS[length], 0)
    return result


def equal(s, j=0, c=0):
    # Equation (11), with the odd maximal j handled by two singletons.
    if 2 * j > s:
        u = (s - 1) // 4
        return single(s, u).append(single(s, j - 2 - u))
    lengths = [3] * c + [2] * j + [1] * (s - 2 * j - 3 * c)
    return chain(PAIRS[lengths[0]], lengths[1:])


def with_ones(s, j):
    if s not in (2, 5):
        return equal(s, j)
    # Use one slot per pair for s=2 and two for s=5 before using odd maxima.
    a = [j // 3 + int(i < j % 3) for i in range(3)]
    return equal(s, a[0]).append(equal(s, a[1])).append(equal(s, a[2]))


def translation(s):
    # H is the Klein group for s=2 and cyclic of order five for s=5.
    h = 4 if s == 2 else 5
    r = [(i, h + i, 2 * h + i) for i in range(h)]
    if s == 2:
        f = [(i, h + (i ^ 1), 2 * h + (i ^ 3)) for i in range(h)]
    else:
        f = [(i, h + (i + 1) % h, 2 * h + (i + 2) % h) for i in range(h)]
    result = Piece(images(3 * h, r), images(3 * h, f), list(range(h)))
    if s == 5:
        five = THREE.append(PAIRS[1], 1)
        for _ in range(3):
            result = result.append(five)
    return result


def no_ones(s):
    if s == 2:
        pair = equal(2)
        yield "b0", pair.append(pair).append(pair)
        yield "b4", translation(2)
        extra = table(8, [(1, 2, 3, 4, 5), (6, 7, 8)],
                      [(1, 7, 4, 6, 2), (5, 3, 8)], [1, 8])
        yield "extra", extra.append(pair)
    elif s == 5:
        for c in range(4):
            parts = [equal(5, c=int(i < c)) for i in range(3)]
            yield f"b{2*c}", parts[0].append(parts[1]).append(parts[2])
        yield "b8", translation(5)
    else:
        for c in range(int(s >= 6), s // 3 + 1):
            yield f"b{2*c}", equal(s, c=c)
        if s >= 6:
            yield "extra", chain(PAIRS[4], [1] * (s - 4))


def generate():
    for s, piece in PAIRS.items():
        yield piece.row(f"L10-{s}", [s, s], s > 1, True)
    yield THREE.row("L11-3", [3], True)
    yield equal(2).row("L11-2-2", [2, 2])
    p = table(6, [(1, 2, 3, 4), (5, 6)], [(1, 5), (2, 4, 3, 6)], [2, 5])
    yield p.row("L11-2-4", [2, 4])
    p = table(8, [(1, 2, 3), (4, 5, 6), (7, 8)],
              [(1, 7), (2, 4, 6), (3, 8, 5)], [2, 5, 7], (4,))
    yield p.row("L11-2-6", [2, 6], True)
    yield equal(4, c=1).row("L11-4-4", [4, 4], True)
    for s in range(2, 14):
        target = [s] * (6 if s in (2, 5) else 2)
        yield absorb(s).row(f"L12-{s}", target + [2, 4], s >= 6, s == 4)
    for s in range(2, 14):
        target = [s] * (6 if s in (2, 5) else 2)
        for j in range(1, (sum(target) + 3) // 4 + 1):
            yield with_ones(s, j).row(f"L14-{s}-j{j}", target, s >= 6, s == 4)
        for key, piece in no_ones(s):
            yield piece.row(f"L14-{s}-{key}", target, s >= 6, s == 4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the checked-in file")
    args = parser.parse_args()
    data = "[\n" + ",\n".join("  " + json.dumps(row, separators=(",", ":"))
                             for row in generate()) + "\n]\n"
    if args.check:
        if data != PATH.read_text(encoding="utf-8"):
            raise SystemExit("witnesses.json differs from the deterministic construction")
        print("Finite certificates reproduce exactly.")
    else:
        PATH.write_text(data, encoding="utf-8")
