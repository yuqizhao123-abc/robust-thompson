"""Turn a finite cycle table into ordinary Lean proofs. No verification is trusted to Python."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "certs" / "witnesses.json"
OUT = ROOT / "Thompson" / "Data"


def seq(xs, fn=str):
    return "[" + ",".join(map(fn, xs)) + "]"


def flatten(xss):
    return [x for xs in xss for x in xs]


def rot(xs, x):
    i = xs.index(x)
    return xs[i:] + xs[:i]


def cut(row, mode):
    """Cut one cycle twice at an internal point, or cut each of two cycles once."""
    ts = row["cycles"]
    if mode == "fixed":
        return [], [[i] for i in range(row["n"])]
    if mode == "link":
        i, j, x = row["crossing"][0]
        u = rot(ts[j], row["F"].index(x))
        return [(x, rot(ts[i], x)[1:], u[1:] + u[:1])], ts[2:]
    if mode == "closed":
        return [], ts
    ports = []
    indices = set()
    for i, x in row["internal"]:
        w = rot(ts[i], x)
        d = w.index(row["F"].index(x))
        ports.append((x, w[1:d + 1], w[d + 1:]))
        indices.add(i)
    return ports, [w for i, w in enumerate(ts) if i not in indices]


def emit(row, mode):
    ps, ts = cut(row, mode)
    name = row["id"].replace("-", "_") + "_" + mode
    rc = row["rcycles"]
    fc = rc if mode == "fixed" else row["fcycles"]
    source = "⟨" + ",".join(str(row["source"].count(i)) for i in range(1, 6)) + "⟩"
    active = [1 + len(l) + len(u) for x, l, u in ps]
    closed = seq(map(len, ts))
    indices = [x for x, _, _ in ps]
    order = seq(indices + flatten([l+u for x, l, u in ps]) + flatten(ts))
    link = mode == "link"
    prop = f"Link {source} {active[0]} {closed}" if link else f"Build {source} {seq(active)} {closed}"

    def label(i):
        return f"n+{i}"

    def ext(i):
        return "y" if link else f"z (n+{i})"

    def blue(i):
        return ext(i) if i in indices else label(i)

    def port(p):
        x, l, u = p
        return f"⟨{label(x)},{seq(l, label)},{seq(u, label)}⟩"

    def pair(p):
        r, f = p
        return f"({seq(r, label)},{seq(f, blue)})"

    def perm(words, shift):
        return f"List.Perm.map {shift} (show {seq(flatten(words))}.Perm {order} by decide)"

    change = "".join(f"if i = {i} then {ext(i)} else " for i in indices)
    shift = f"(fun i => {change}n+i)" if indices else "(n+·)"
    slots = port(ps[0]) if link else seq(ps, port)
    mark = "(by simp [Marked])"
    for w in reversed(rc):
        side = "inl" if len(w) == 1 else "inr"
        mark = f"(push ⟨Nat.zero_lt_succ _,rfl,.{side} rfl⟩\n      {mark})"
    args = seq(zip(rc, fc), pair)
    # Ground substitutions use the projections of the input equalities.
    # 'simp only' and 'grind' produce ordinary proof terms.
    return f"""
theorem {name} : {prop} := by
  intro n
  refine ⟨{slots}, {seq(ts, lambda w: seq(w,label))},
    {'rfl' if link else '.rfl'}, .rfl, fresh n {order} (by decide), ?_⟩
  intro {'y' if link else 'z'}
  refine ⟨{args}, ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact {mark}
  · exact {perm(rc, '(n+·)')}
  · exact {perm(fc, shift)}
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.{'link' if link else 'live'}, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind
"""


def modules(rows):
    groups = {}
    for row in rows:
        key, s, *_ = row["id"].split("-")
        module = "Initial" if key in ("L10", "L11") else "Block" + s
        modes = ["closed"] if key == "L10" else ["active"]
        if key == "L10" and s == "1":
            modes.append("link")
        if key in ("L12", "L14") and s == "4":
            modes.append("link")
            if key == "L14":
                modes.append("fixed")
        for mode in modes:
            groups.setdefault(module, []).append(emit(row, mode))
    for module, proofs in groups.items():
        yield module, """import Thompson.Seeds

/- Generated from certs/witnesses.json by scripts/emit.py. -/
namespace Thompson.Seeds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
""" + "".join(proofs) + "\nend Thompson.Seeds\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    for key, content in modules(json.loads(TABLE.read_text(encoding="utf-8"))):
        file = OUT / (key + ".lean")
        if args.check:
            if file.read_text(encoding="utf-8") != content:
                raise SystemExit(f"Stale Lean data in {file.name}")
        else:
            file.write_text(content, encoding="utf-8")
