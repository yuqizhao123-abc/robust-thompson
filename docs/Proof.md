# Reading the formal proof

[Theorem 1](../Thompson/Main.lean) has two inclusions. One follows from parity. For the other, the proof starts with an arbitrary even permutation, constructs a marked realization for a refinement of the prescribed cycle type, and merges cycles to recover that type.

## From the paper to the Lean files

| Manuscript | Files | Main result or construction |
| --- | --- | --- |
| §1.3, equation (2) | [Words](../Thompson/Words.lean), [Factor](../Thompson/Factor.lean), [Product](../Thompson/Product.lean) | `factor` transports a realization to given labels. `product_iff` passes between $R^{-1}F$ and a literal product $xy$. |
| Lemma 4 and Corollary 5 | [Merge](../Thompson/Merge.lean) | `merge` reserves old singletons, restores common fixed points and merges the remaining words. |
| Lemma 6 | [Open](../Thompson/Open.lean), [Join](../Thompson/Join.lean) | `OpenProof.grow` lengthens a designated cycle while preserving all openings needed for subsequent joins. |
| Lemmas 7 and 11, Proposition 8 | [DecompGrammar](../Thompson/DecompGrammar.lean), [Decomp](../Thompson/Decomp.lean), [Realize](../Thompson/Realize.lean) | `smallPlan` and `largePlan` produce plans. `realize` interprets a plan after selecting the sources. |
| Lemmas 10, 11, 12 and 14 | [Data](../Thompson/Data), [Catalogue](../Thompson/Catalogue.lean) | Explicit cyclic words and proofs provide the finite constructions. `rules` proves every field of the abstract interface [Rules](../Thompson/Rules.lean). |
| Lemma 13 and Proposition 9 | [MatchBins](../Thompson/MatchBins.lean), [MatchMenus](../Thompson/MatchMenus.lean), [Matching](../Thompson/Matching.lean) | `matching` selects sources and proves they fit the requested parts with the correct number of singletons. |
| §3.3 | [Reduction](../Thompson/Reduction.lean), [Main](../Thompson/Main.lean) | `reduction` combines the two support regimes. `allEvenTypes` instantiates the rules and applies merging. |
| The two inclusions | [Parity](../Thompson/Parity.lean), [Cover](../Thompson/Cover.lean), [Class](../Thompson/Class.lean) | `product_even` and `cover_of_square` give the equivalence. `conjugacyClassSquare` states equality of the two predicates. |

## Cycle words and labels

A word $[a_1,\ldots,a_m]$ denotes one cycle. The predicate `Loop r f` requires a nonempty word and the equations $f(a_i)=r(a_{i+1})$, cyclically. Thus `Reads id g t` says the words in $t$ are cycles of $g$. The predicate `HasType` additionally checks that the flattened words enumerate the ground set once and their lengths are a reordering of the prescribed parts.

A source consists of pairs of words of equal length. Each nonsingleton pair starts at a common mark. Singleton pairs may have different labels. In a closed construction the two lists of source words and the target words all enumerate the same set without repetitions. The predicate `Follows` requires every pair of maps reading the source words to satisfy the product equations on the target words. The lemma `Factor.read_exists` supplies maps reading the words, and `factor` relabels them onto the specified target.

## How repeated joining is checked

Section 2.2 of the paper recalls how [Larsen and Tiep, Lemma 3.3](https://arxiv.org/pdf/2305.04806#page=6) use a transposition to add two fixed points to a cycle. Lemma 6 of the paper allows two cycles of arbitrary lengths to be joined to an existing cycle at an internal point.

Cut a target cycle at a point $x$ and at the arrow in $F$ ending at $x$. Temporarily give the copy of $x$ in $F$ an external label $a$. The assertion `Arc r f a [v₁,…,vₘ] b` expresses

$$
a=r(v_1),\qquad f(v_i)=r(v_{i+1}),\qquad f(v_m)=b.
$$

An empty path means $a=b$. An internal point gives two paths, one from $f(a)$ to $a$ and one from $x$ to $r(x)$. A crossing point $y$ in a separate piece gives paths from $f(a)$ to $r(y)$ and from $y$ to $a$.

To join, put $y$ in the first piece's external slot. In the second piece, keep $a$ free. The new first path runs from $f(a)$ to $r(y)$, passes through the vertex $y$, follows the old path from $f(y)$ to $y$, and continues from $y$ to $a$. The second path from $x$ to $r(x)$ survives. This is the same pair of conditions as before, so the operation can be iterated. Closing sets external labels to their original values. The formal proof tracks the labels in both factors through each insertion.

## Decomposition and matching

The planning stage records a fixed source and a list of block indices. If the target moves at most 138 points, the proof sets aside all its fixed points and uses only twos, threes and fours for the remaining target. If it moves more than 138 points, the residual bound is $42+8\cdot12=138$. If the exceptional pair $(2,4)$ occurs, absorption uses one nontrivial block of size at most 30 before any fixed-point blocks are added. This gives the bound 168 on the fixed source. In this second case at most seven target fixed points are reserved, so the total slack required is $168+30+7=205$.

The proof of matching treats a refinement as a list of sums. The predicate `Pack` carries the counts of parts of sizes one through five. A selected source may use a five to handle the jump from zero to four threes in an index-two block, or two fours to reduce the number of threes in a long block. Both repairs are proved in `Matching.meet`. During merging, all old singletons are kept as singletons. The restored common fixed points are available for other sums.

## Scope of the intermediate results

The Lean theorem `merge` proves the consequence of Lemma 4 and Corollary 5 needed for Theorem 1. The initial source has parts of size at most five. After restoring the reserved fixed points, the proof produces a marked realization of the prescribed factor type. For Lemma 6, the proof uses the internal-point extension for arbitrary lengths and checks the finite constructions for the other joins directly. For Proposition 8, the choices range over the explicit menus in Lemma 14. These are all the choices required by Proposition 9. The proof of Lemma 13 supplies the attainable counts and replacement properties used by the matching argument. These specializations leave the hypotheses and conclusion of Theorem 1 unchanged.

## Audit boundary

The import graph of [Thompson.lean](../Thompson.lean) uses only `Init` and `Std` from the toolchain. The generated files are Lean proof terms and tactic scripts. Their data are checked for distinctness, lengths, markings and cycle equations. The kernel checks the assembly of these finite constructions into the unbounded theorem.

[Audit.lean](../Audit.lean) reports transitive axiom dependencies. [Replay.lean](../Replay.lean) rechecks the safe, total declarations using Lean's own kernel replay API. The Python generator can be replaced without changing the trust required for a successful Lean build. The separate Python solver provides concrete products and has no role in the proof of the general theorem.
