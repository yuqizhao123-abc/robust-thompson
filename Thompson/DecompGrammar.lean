import Thompson.Basic

/-! The construction grammar for Sections 4.1–4.3.

A derivation of `Raw μ η ss` prescribes all source parts in η and leaves one
free choice per block in ss.  Only the exceptional pair produces a four.
All blocks here serve nontrivial target cycles.  Fixed points are handled
after any absorption, so that the block used for absorption is never one
that had to realize eight fixed points.
-/

namespace Thompson

inductive Raw : List Nat → Counts → List Nat → Prop
  | nil : Raw [] 0 []
  | perm {μ ν η ss} (p : μ.Perm ν) (h : Raw μ η ss) : Raw ν η ss
  | union {μ ν η θ ss ts} (h : Raw μ η ss) (k : Raw ν θ ts) :
      Raw (μ ++ ν) (η + θ) (ss ++ ts)
  | short (s : Nat) (lo : 2 ≤ s) (hi : s ≤ 5) :
      Raw (List.replicate (q s) s) 0 [s]
  | long (s u v : Nat) (lo : 6 ≤ s) (hi : s ≤ 13) :
      Raw [s + 8*u, s + 8*v] 0 (s :: List.replicate (u+v) 4)
  | odd (t u : Nat) :
      Raw [3+2*t+8*u] ⟨0,t,1,0,0⟩ (List.replicate u 4)
  | pair22 : Raw [2,2] ⟨0,2,0,0,0⟩ []
  | pair24 : Raw [2,4] ⟨0,1,0,1,0⟩ []
  | pair26 (t u : Nat) :
      Raw [2,6+2*t+8*u] ⟨0,1+t,2,0,0⟩ (List.replicate u 4)
  | pair44 (t r u v : Nat) :
      Raw [4+2*t+8*u,4+2*r+8*v] ⟨0,1+t+r,2,0,0⟩ (List.replicate (u+v) 4)

/-- Source for the block with an extra target pair (2,4) in Lemma 12. -/
def absorption (s : Nat) : Counts :=
  if 6 ≤ s then ⟨0,s-3,4,0,0⟩ else ⟨0,if s = 2 ∨ s = 5 then 3*s else s,2,0,0⟩

inductive Plan : List Nat → Counts → List Nat → Prop
  | direct {μ η ss} (h : Raw μ η ss) : Plan μ η ss
  | absorb {μ t b s ss} (h : Raw μ ⟨0,t+1,b,1,0⟩ (s::ss)) :
      Plan μ (⟨0,t,b,0,0⟩ + absorption s) ss
  | fixed {μ η ss} (r : Nat) (h : Plan μ η ss) :
      Plan (List.replicate (8*r) 1 ++ μ) η (List.replicate r 4 ++ ss)

end Thompson
