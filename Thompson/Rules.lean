import Thompson.DecompGrammar
namespace Thompson

/-- Membership in a block family with optional absorption of (2,4). -/
inductive Block : Nat → Counts → List Nat → Prop
  | menu {s c} (v : Valid s) (m : Menu s c) : Block s c []
  | absorb {s} (v : Valid s) : Block s (absorption s) [2,4]

/-- The open cycles A may be extended, while D contains the closed cycles. -/
structure Rules (Build : Counts → List Nat → List Nat → Prop)
    (Link : Counts → Nat → List Nat → Prop) : Prop where
  nil : Build 0 [] []
  union : ∀ {a b A D C E}, Build a A D → Build b C E → Build (a+b) (A++C) (D++E)
  perm : ∀ {a A A' D D'}, Build a A D → List.Perm A A' → List.Perm D D' → Build a A' D'
  close : ∀ {a A D}, Build a A D → Build a [] (A++D)
  grow : ∀ {a b d A D k E}, Build a (d::A) D → Link b k E → Build (a+b) ((d+k)::A) (D++E)
  short : ∀ {s c D}, Block s c D → s ≤ 5 → Build c [] (List.replicate (q s) s ++ D)
  long : ∀ {s c D}, Block s c D → 6 ≤ s → Build c [s,s] D
  eight : ∀ {c D}, Block 4 c D → Link c 8 D
  fixed : ∀ {c}, Menu 4 c → Build c [] (List.replicate 8 1)
  two : Link ⟨0,1,0,0,0⟩ 2 []
  odd : Build ⟨0,0,1,0,0⟩ [3] []
  p22 : Build ⟨0,2,0,0,0⟩ [] [2,2]
  p24 : Build ⟨0,1,0,1,0⟩ [] [2,4]
  p26 : Build ⟨0,1,2,0,0⟩ [6] [2]
  p44 : Build ⟨0,1,2,0,0⟩ [4,4] []
end Thompson
