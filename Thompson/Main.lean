import Thompson.Cover
import Thompson.Catalogue
import Thompson.Merge
import Thompson.Realize
import Thompson.Reduction

/-!
# Theorem 1 of The sharp exponent in the robust Thompson conjecture for alternating groups

The output is a pointwise equivalence for every map g on the enumerated
ground set. Neither inclusion assumes a cycle decomposition of g as input.
-/
namespace Thompson
open List

/-- The constructive core. Both factors and the target are described by cyclic words. -/
theorem allEvenTypes (ds μ : List Nat) (hd : Pos ds) (hp : Pos μ) (he : EvenType μ)
    (hm : ds.sum = μ.sum) (hgap : 4*ds.length + 205 ≤ ds.sum) : Square ds μ := by
  obtain ⟨ν,η,ss,c,k,plan,sel,perm,pack,bound⟩ := reduction ds μ hd hp he hm hgap
  have h : Build (η+c) [] ν := realize rules plan sel
  obtain ⟨s,t,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    merge ds ν (η+c) k hd (OpenProof.square h) pack bound
  exact ⟨s,t,h₁,h₂,h₃,h₄,h₅,h₆.trans perm.symm,h₇⟩

/-- The stronger slack bound used in Section 3.3, on any duplicate-free list of labels. -/
theorem classSquare_205 (xs : Word) (ds : List Nat) (hn : xs.Nodup)
    (hd : Pos ds) (hm : ds.sum = xs.length) (hgap : 4*ds.length + 205 ≤ xs.length)
    (g : Label) : ClassSquare xs ds g ↔ Alternating xs g := by
  refine ⟨product_even hn,cover_of_square hn ?_ g⟩
  intro μ hp he hs
  exact allEvenTypes ds μ hd hp he (hm.trans hs.symm) (by omega)

/-- Theorem 1 as stated. Parts of size one are included in ds.length.
The subtraction is on natural numbers. Positivity of n excludes ds = []. -/
theorem theorem1 (n : Nat) (hn : 0 < n) (ds : List Nat)
    (hd : Pos ds) (hm : ds.sum = n) (h : ds.length ≤ n/4 - 100) (g : Label) :
    ClassSquare (range n) ds g ↔ Alternating (range n) g := by
  have pos : 0 < ds.length := by
    cases ds with
    | nil => simp at hm; omega
    | cons => simp
  exact classSquare_205 (range n) ds nodup_range hd (by simpa)
    (by rw [length_range]; omega) g

/-- The same assertion with both sides written out in labels, cycle types and inversions. -/
theorem theorem1_explicit (n : Nat) (hn : 0 < n) (ds : List Nat)
    (hd : ∀ d ∈ ds, 0 < d) (hm : ds.sum = n) (h : ds.length ≤ n/4 - 100)
    (g : Nat → Nat) :
    (∃ x y : Nat → Nat, HasType (range n) ds x ∧ HasType (range n) ds y ∧
        ∀ i < n, x (y i) = g i) ↔
    ((range n).map g).Perm (range n) ∧
      Sign.inv ((range n).map g) % 2 = Sign.inv (range n) % 2 := by
  simpa only [ClassSquare, Alternating, mem_range] using theorem1 n hn ds hd hm h g

end Thompson
