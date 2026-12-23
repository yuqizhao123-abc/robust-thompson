# Permutation certificates

Python 3.9 or later suffices. All commands below run at the repository root.

```sh
python3 certs/generate.py --check
python3 certs/check.py
python3 -m unittest discover -s certs -v
```

## Finite cases

[generate.py](generate.py) reconstructs the marked realizations directly from the constructions in the paper. Running it without `--check` regenerates [witnesses.json](witnesses.json). [check.py](check.py) imports neither the generator nor the solver. It builds the list of obligations independently and rejects missing, duplicate and unexpected identifiers.

| IDs | Number | Verified properties |
| --- | ---: | --- |
| L10 | 4 | Equal pairs, with crossings and the required internal points |
| L11 | 5 | Initial cycles, with internal points on every cycle that may grow |
| L12 | 12 | Each block together with the exceptional pair of lengths 2 and 4 |
| L14 | 98 | One source for each allowed positive singleton count, every listed zero-singleton choice and all additional sources |

Points and cycle indices start at zero. Each row stores the degree `n`, image arrays `R` and `F`, a list `M` of marks and the two types `source` and `target`. Lists `rcycles`, `fcycles` and `cycles` enumerate the cycles of $R$, $F$ and $R^{-1}F$ respectively, including fixed points. The checker verifies every arrow and checks that each list covers every point exactly once. In these witnesses each nontrivial factor cycle starts with its unique mark, and all factor singletons are unmarked. Corresponding marked cycles in the two factors start with the same point.

An `internal` entry `[i,x]` certifies that $x$ is unmarked and both $x$ and $F^{-1}(x)$ lie in target cycle $i$. A `crossing` entry `[i,j,y]` certifies that $y$ is unmarked, $y$ lies in cycle $i$ and $F^{-1}(y)$ in cycle $j$. The designated pair has indices 0 and 1. In L12 the two reserved cycles come last. Only the points required by each lemma are listed.

## Constructing a factorization

[solve.py](solve.py) implements the argument of Sections 2–5. It accepts a nonempty partition $\lambda$ of $n$ with $n-4\ell(\lambda)\ge205$, the bound used in Section 3.3. This includes the stated range of Theorem 1. Give the target by cycle type or by an exact even permutation.

```sh
python3 certs/solve.py --source 211,207,1 --target '30*8,22*8,1*3' > product.json
python3 certs/check.py --product product.json
```

The solver constructs a factorization for the 419-point example on page 8 of the paper. It uses the same cycle types but groups the twos and threes differently. The notation `30*8` means eight parts of size 30. For a specific permutation use `--permutation g.json` in place of `--target`, where the file contains a zero-based JSON image array. A target type alone specifies the representative on consecutive intervals. The output includes `lambda`, `g`, `x` and `y`. The checker recomputes both factor types and tests `x[y[i]] == g[i]` for every point. To bind this check to a separately supplied request, call the Python interface.

```python
from certs import check, solve

lam = [211, 207, 1]
g = solve.representative([30, 22] * 8 + [1] * 3)
answer = solve.solve(lam, g)
check.check_product(answer, lam, g)
```

The tests include both support regimes, all twelve absorber indices, the two special replacements in Proposition 9, corrupted inputs and 1,000 deterministic randomized instances with relabeling. A successful product check certifies the supplied instance. The tests alone do not prove that the construction succeeds for all inputs.
