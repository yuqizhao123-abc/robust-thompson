"""Independent verification by direct permutation arithmetic. No imports from the solver."""
import argparse
import json
import sys
from pathlib import Path

PATH = Path(__file__).with_name("witnesses.json")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def integers(xs):
    return isinstance(xs, list) and all(type(x) is int for x in xs)


def permutation(p, n):
    require(integers(p) and sorted(p) == list(range(n)), "invalid permutation")


def cycle_type(p):
    permutation(p, len(p))
    seen, parts = set(), []
    for x in range(len(p)):
        if x in seen:
            continue
        size = 0
        while x not in seen:
            seen.add(x)
            size += 1
            x = p[x]
        parts.append(size)
    return sorted(parts)


def inverse(p):
    result = [None] * len(p)
    for x, y in enumerate(p):
        result[y] = x
    return result


def listed_cycles(p, parts, cycles):
    require(isinstance(cycles, list) and all(integers(c) and c for c in cycles),
            "invalid cycle list")
    require(list(map(len, cycles)) == parts, "incorrect cycle lengths")
    permutation([x for c in cycles for x in c], len(p))
    index = {}
    for i, c in enumerate(cycles):
        for j, x in enumerate(c):
            require(p[c[j - 1]] == x, "incorrect cycle arrow")
            index[x] = i
    return index


def specs():
    """Reconstruct the finite obligations without reading certificate metadata."""
    for r, source in enumerate(([2], [1, 3], [3, 3], [4, 4]), 1):
        yield f"L10-{r}", source, [r, r], [] if r == 1 else [0, 1], True
    yield "L11-3", [3], [3], [0], False
    yield "L11-2-2", [2, 2], [2, 2], [], False
    yield "L11-2-4", [2, 4], [2, 4], [], False
    yield "L11-2-6", [2, 3, 3], [2, 6], [1], False
    yield "L11-4-4", [2, 3, 3], [4, 4], [0, 1], False
    for s in range(2, 14):
        target = [s] * (6 if s in (2, 5) else 2)
        B = sum(target)
        extend = [0, 1] if s >= 6 else []
        cross = s == 4
        b = 4 if s >= 6 else 2
        source = [2] * ((B + 6 - 3 * b) // 2) + [3] * b
        yield f"L12-{s}", source, target + [2, 4], extend, cross
        for j in range(1, (B + 3) // 4 + 1):
            if s == 5:
                b = j - 2 * max(j - 6, 0)
            elif s % 2 == 1 and 2 * j > s:
                b = j - 2
            else:
                b = j
            require(0 <= b <= j and (s != 4 or b == j), "invalid ones profile")
            source = [1] * j + [2] * ((B - j - 3 * b) // 2) + [3] * b
            yield f"L14-{s}-j{j}", source, target, extend, cross
        choices = {2: [0, 4], 3: [0, 2], 4: [0, 2], 5: [0, 2, 4, 6, 8]}
        counts = choices.get(s, range(2, 2 * (s // 3) + 1, 2))
        require(4 * max(counts) >= B, "insufficient maximum in Lemma 14(ii)")
        for b in counts:
            source = [2] * ((B - 3 * b) // 2) + [3] * b
            yield f"L14-{s}-b{b}", source, target, extend, cross
        if s >= 6 or s == 2:
            source = [2, 2, 3, 5] if s == 2 else [2] * (s - 4) + [4, 4]
            yield f"L14-{s}-extra", source, target, extend, cross


def check_row(row, source, target, extend, cross):
    n = sum(target)
    require(type(row["n"]) is int and row["n"] == n, "degree differs from specification")
    for key, expected in (("source", source), ("target", target)):
        require(integers(row[key]) and row[key] == expected, f"wrong {key} type")
    require(integers(row["M"]) and row["M"] == sorted(set(row["M"]))
            and all(0 <= x < n for x in row["M"]), "invalid marks")
    marks = set(row["M"])
    R, F = row["R"], row["F"]
    for p, data in ((R, row["rcycles"]), (F, row["fcycles"])):
        permutation(p, n)
        listed_cycles(p, source, data)
        for c in data:
            require(marks.intersection(c) == ({c[0]} if len(c) > 1 else set()),
                    "expected precisely the initial points of nontrivial cycles as marks")
    for a, b in zip(row["rcycles"], row["fcycles"]):
        require(len(a) == 1 or a[0] == b[0], "marks do not pair factor cycles of equal length")
    invR, invF = inverse(R), inverse(F)
    E = [invR[y] for y in F]
    index = listed_cycles(E, target, row["cycles"])
    ins, crossings = row["internal"], row["crossing"]
    require(isinstance(ins, list) and all(integers(t) and len(t) == 2 for t in ins)
            and [t[0] for t in ins] == extend, "missing or extra internal point")
    for i, x in ins:
        require(x in index and x not in marks and index[x] == index[invF[x]] == i,
                "invalid internal point")
    require(isinstance(crossings, list) and len(crossings) == int(cross)
            and all(integers(t) and len(t) == 3 for t in crossings), "missing or extra crossing")
    for i, j, y in crossings:
        require(y in index and y not in marks and {i, j} == {0, 1}
                and index[y] == i and index[invF[y]] == j, "invalid crossing point")


def check_catalog(rows):
    require(isinstance(rows, list), "expected a JSON array")
    pending = {name: spec for name, *spec in specs()}
    for row in rows:
        name = row["id"]
        require(name in pending, f"unknown or repeated identifier {name}")
        try:
            check_row(row, *pending.pop(name))
        except ValueError as e:
            raise ValueError(f"{name}: {e}") from e
    require(not pending, f"missing rows {sorted(pending)}")


def check_product(data, source=None, target=None):
    """Optionally bind the witness to a separate request to detect input substitution."""
    lam, g, x, y = data["lambda"], data["g"], data["x"], data["y"]
    require(integers(lam) and lam and min(lam) > 0, "expected a nonempty partition")
    n = sum(lam)
    require(n >= 4 * len(lam) + 205, "degree outside the solver's stated range")
    permutation(g, n)
    if source is not None:
        require(sorted(lam) == sorted(source), "wrong input partition")
    if target is not None:
        require(g == target, "wrong input permutation")
    require((n - len(cycle_type(g))) % 2 == 0, "odd target")
    permutation(x, n)
    permutation(y, n)
    require(cycle_type(x) == cycle_type(y) == sorted(lam), "incorrect factor cycle type")
    require([x[z] for z in y] == g, "incorrect product")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product", metavar="FILE", help="verify a solver result, '-' for stdin")
    args = parser.parse_args()
    if args.product is None:
        rows = json.loads(PATH.read_text(encoding="utf-8"))
        check_catalog(rows)
        print(f"Checked all {len(rows)} finite marked realizations.")
    else:
        raw = sys.stdin.read() if args.product == "-" else Path(args.product).read_text(encoding="utf-8")
        data = json.loads(raw)
        check_product(data)
        print(f"Checked both cycle types and x y = g on {len(data['g'])} points.")
