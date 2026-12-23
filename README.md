# The sharp exponent in the robust Thompson conjecture for alternating groups

**Yuqi Zhao** · [yuqi.zhao012@gmail.com](mailto:yuqi.zhao012@gmail.com) · Preprint

[![Verify Theorem 1](https://github.com/yuqizhao123-abc/robust-thompson/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/yuqizhao123-abc/robust-thompson/actions/workflows/verify.yml)

[**Read the preprint (PDF)**](paper/The-sharp-exponent-in-the-robust-Thompson-conjecture-for-alternating-groups.pdf) · [**Lean proof of Theorem 1**](Thompson/Main.lean) · [**Proof guide**](docs/Proof.md)

We prove that for every fixed $\delta>0$ and all sufficiently large $n$, every conjugacy class $C$ of $A_n$ with $|C|\ge |A_n|^{3/4+\delta}$ satisfies $C^2\supseteq A_n\setminus\lbrace 1\rbrace$. This answers a question of [Keller, Lifshitz, Marmor and Sheinfeld](https://arxiv.org/pdf/2609.31453#page=3) about the optimal exponent.

The obstruction at the endpoint comes from [Bertram’s theorem on products of two cycles](https://www.sciencedirect.com/science/article/pii/0097316572901021). As [Keller et al. observed on p. 3](https://arxiv.org/pdf/2609.31453#page=3), the square of a class of permutations with one long cycle and the remaining points fixed can miss nonidentity elements of $A_n$. For $n=4m$ with $m$ even, Proposition 15 considers this example with cycle length $3m-1$ and checks that $|C|>(n!)^{3/4}>|A_n|^{3/4}$ for all sufficiently large such $m$.

## Theorem 1 in Lean 4

The main ingredient is the following theorem for $S_n$. The passage to $A_n$ in Theorem 2 also uses [Larsen and Tiep, Theorem 3](https://arxiv.org/pdf/2305.04806#page=1) for conjugacy classes that split.

Let $n$ be a positive integer and let $C_\lambda$ be the conjugacy class of cycle type $\lambda$ in $S_n$. Count fixed points as cycles. The theorem states

$$
\ell(\lambda) \le \lfloor n/4 \rfloor - 100
\quad\Longrightarrow\quad C_\lambda^2=A_n.
$$

The Lean proof also establishes the stronger sufficient condition $4\ell(\lambda)+205\le n$ used in Section 3.3. There is no upper bound on $n$ in either result.

[Conjugacy class formulation](Thompson/Class.lean) · [Constructing examples](certs/README.md)

## Verify the proof

The project uses Lean **4.24.0** and its standard library. The [toolchain file](lean-toolchain) pins the version. With [Elan](https://github.com/leanprover/elan) on your path, run these commands at the repository root.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The first command builds the proof from Lean source. The second runs [Audit.lean](Audit.lean) to print the statement of `theorem1_explicit` and the axiom dependencies of the main results. The expected axiom set is `propext`, `Classical.choice` and `Quot.sound`. The third command asks the Lean kernel to replay the project declarations over a fresh environment starting with `Init` and `Std`. It also rejects additional axiom declarations.

For a clean build, the axiom check, kernel replay and all supplementary Python checks, run

```sh
python3 scripts/check.py --clean
```

The Python tools need Python 3.9 or later and use only the standard library. All Lean sources, including the finite constructions, are checked in. The proof can be built without running Python. The [GitHub Actions workflow](.github/workflows/verify.yml) is configured to run the checks on pushes and pull requests.

## What is proved

| Lean declaration | Statement |
| --- | --- |
| [`Thompson.theorem1_explicit`](Thompson/Main.lean) | For every map $g$ on the labels, $g=xy$ for some $x,y$ of type $\lambda$ if and only if $g$ is a permutation with even inversion parity, under the stated bound. |
| [`Thompson.conjugacyClassSquare`](Thompson/Class.lean) | The square of the class of any representative of type $\lambda$ equals the alternating group, as predicates on maps. |
| [`Thompson.classOfType`](Thompson/Class.lean) | Every partition of the degree has a representative. Its conjugacy class consists exactly of maps with that cycle type. |
| [`Thompson.classSquare_205`](Thompson/Main.lean) | The stronger slack bound on any finite list of distinct natural-number labels. |

The ground set is enumerated by `List.range n`, starting at zero. A function on natural numbers represents a permutation when its image list is a reordering of the ground set. Only its values on the ground set matter. Products act from right to left. [Cycle decomposition](Thompson/Cycles.lean), [uniqueness of the cycle type](Thompson/Unique.lean), [conjugacy](Thompson/Conjugacy.lean) and [parity](Thompson/Parity.lean) are proved in this model.

**Scope.** Lean verifies Theorem 1, including both inclusions. Theorem 2, Corollary 3 and Proposition 15 are outside this formalization. The [proof guide](docs/Proof.md) describes the forms of the intermediate results used in Lean.

## Try the 419-point example

For $\lambda=(211,207,1)$ and $\mu=(30^8,22^8,1^3)$, the following commands construct and independently check a factorization of a representative of type $\mu$.

```sh
python3 certs/solve.py --source 211,207,1 --target '30*8,22*8,1*3' > product.json
python3 certs/check.py --product product.json
```

The file contains image arrays for $g,x,y$. The checker verifies the cycle types of both factors and all 419 identities $x(y(i))=g(i)$. The [solver](certs/solve.py) also accepts a specific even permutation. This implementation is tested separately from the Lean theorem.

## AI disclosure

The Lean formalization, machine-readable witnesses for the finite constructions in the paper, Python code and repository documentation were prepared with the assistance of OpenAI Codex. The manuscript describes the use of ChatGPT and Gemini on page 15.
