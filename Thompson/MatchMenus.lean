import Thompson.MatchBins

/-!
# Combining block menus (Sections 5.2–5.3)

`Hit` remembers the two alternatives at the gap in the menu of index two.
`Span` summarizes the selectable sources on a list of blocks without ones.
-/
namespace Thompson.Matching

def Hit (P : Counts → Prop) (n f b : Nat) : Prop :=
  Fits P n f b 0 0 ∨
    (0 < b ∧ Fits P n f (b+2) 0 0 ∧ Fits P n f (b-1) 0 1)

structure Span (P : Counts → Prop) (n t r : Nat) : Prop where
  ordered : t ≤ r
  minimum : 12*t ≤ n
  capacity : n ≤ 8*r
  change : ∀ h, h ≤ t → Fits P n 0 (2*(t-h)) (2*h) 0
  full : Fits P n 0 (2*r) 0 0
  supply : ∀ u, t ≤ u → u ≤ r → Hit P n 0 (2*u)

variable {P Q R : Counts → Prop} {n f b n' f' b' t r t' r' N F B₀ : Nat}

theorem Hit.add_right (h : Hit P n f b) (h' : Fits Q n' f' b' 0 0)
    (join : ∀ {x y}, P x → Q y → R (x+y)) (hn : n+n'=N) (hf : f+f'=F)
    (hb : b+b'=B₀) : Hit R N F B₀ := by
  rcases h with h | ⟨hp,hi,hj⟩
  · exact .inl (h.add h' join hn hf hb rfl rfl)
  · exact .inr ⟨by omega, hi.add h' join hn hf (by omega) rfl rfl,
      hj.add h' join hn hf (by omega) rfl rfl⟩

theorem Hit.add_left (h : Hit Q n' f' b') (h' : Fits P n f b 0 0)
    (join : ∀ {x y}, P x → Q y → R (x+y)) (hn : n+n'=N) (hf : f+f'=F)
    (hb : b+b'=B₀) : Hit R N F B₀ := by
  apply h.add_right h' _ (by omega) (by omega) (by omega)
  intro x y hx hy
  rw [Counts.add_comm]
  exact join hy hx

theorem Span.add (h : Span P n t r) (g : Span Q n' t' r')
    (join : ∀ {x y}, P x → Q y → R (x+y)) :
    Span R (n+n') (t+t') (r+r') := by
  have ht := h.ordered
  have ht' := g.ordered
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.minimum
    have := g.minimum
    omega
  · have := h.capacity
    have := g.capacity
    omega
  · intro i hi
    exact (h.change (min i t) (by omega)).add (g.change (i-t) (by omega))
      join rfl rfl (by omega) (by omega) rfl
  · exact h.full.add g.full join rfl rfl (by omega) rfl rfl
  · intro u hu hu'
    by_cases hcut : u ≤ r+t'
    · exact (h.supply (u-t') (by omega) (by omega)).add_right
        (g.change 0 (by omega)) join rfl rfl (by omega)
    · exact (g.supply (u-r) (by omega) (by omega)).add_left
        h.full join rfl rfl (by omega)

private theorem parameters (s : Nat) (hs : Valid s) :
    B s ≤ 30 ∧ B s % 2 = 0 ∧
    baseline s / 2 ≤ top s / 2 ∧ 12*(baseline s/2) ≤ B s ∧ B s ≤ 8*(top s/2) ∧
    3*top s ≤ B s ∧ top s % 2 = 0 ∧ baseline s % 2 = 0 ∧ (s = 2 → top s = 4) := by
  unfold Valid at hs
  by_cases h₂ : s = 2
  · subst s; decide
  by_cases h₅ : s = 5
  · subst s; decide
  simp only [B, q, top, h₂, h₅, baseline, ↓reduceIte, or_self]
  split <;> simp <;> omega

theorem singleton (s j : Nat) (hs : Valid s) (hj : 1 ≤ j) (hm : j ≤ (B s+3)/4) :
    jThrees s j ≤ j ∧ Fits (Menu s) (B s) j (jThrees s j) 0 0 := by
  refine ⟨?_, _, Menu.singleton j hj hm, ?_⟩
  · unfold jThrees
    split
    · omega
    · split <;> omega
  · unfold Valid at hs
    have h₂ : s = 2 → B s = 12 := by rintro rfl; rfl
    by_cases h₅ : s = 5
    · subst s
      change j ≤ 8 at hm
      change j + 2*((30-j-3*(j-2*(j-6)))/2) + 3*(j-2*(j-6)) + 4*0 + 5*0 = 30
      omega
    simp only [jThrees, h₅, ↓reduceIte]
    split
    · rename_i h
      have hn : B s = 2*s := by simp [B,q,h.1,h₅,Nat.mul_comm]
      omega
    · rename_i h
      by_cases htwo : s = 2
      · have := h₂ htwo
        omega
      · have hn : B s = 2*s := by simp [B,q,htwo,h₅,Nat.mul_comm]
        omega

private theorem regular (s u : Nat) (hs : Valid s) (hl : baseline s/2 ≤ u)
    (hh : u ≤ top s/2) (hx : s = 2 → u ≠ 1) :
    Fits (Menu s) (B s) 0 (2*u) 0 0 := by
  obtain ⟨_,hp,_,_,_,hb,_,he,_⟩ := parameters s hs
  refine ⟨_, Menu.regular (2*u) (by omega) (by omega) (by omega)
    (fun h => by have := hx h; omega), by omega⟩

theorem menuSpan (s : Nat) (hs : Valid s) :
    Span (Menu s) (B s) (baseline s/2) (top s/2) := by
  obtain ⟨_,_,ho,hm,hc,_,_,_,h₂⟩ := parameters s hs
  have full := regular s (top s/2) hs ho (by omega) (fun h => by have := h₂ h; omega)
  refine ⟨ho, hm, hc, ?_, full, ?_⟩
  · intro i hi
    by_cases hz : i = 0
    · subst i
      exact regular s (baseline s/2) hs (by omega) ho (by rintro rfl; decide)
    · have hl : 6 ≤ s := by unfold baseline at hi; split at hi <;> omega
      have hb : baseline s = 2 := by simp [baseline,hl]
      have : i = 1 := by omega
      subst i
      rw [hb]
      refine ⟨s-4, Menu.fours hl, ?_⟩
      simp [B,q,show s ≠ 2 by omega,show s ≠ 5 by omega]
      omega
  · intro u hu hu'
    by_cases h : s = 2 ∧ u = 1
    · rcases h with ⟨rfl,rfl⟩
      exact .inr ⟨by decide, full, 2, Menu.five rfl, rfl⟩
    · exact .inl (regular s u hs hu hu' (by omega))

theorem span (ss : List Nat) (hv : ∀ s ∈ ss, Valid s) :
    ∃ t r, Span (Select ss) (weight ss) t r := by
  induction ss with
  | nil =>
    refine ⟨0,0, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · intro h hh
      have : h = 0 := by omega
      subst h
      exact ⟨0, Select.nil, rfl⟩
    · exact ⟨0, Select.nil, rfl⟩
    · intro u _ hu
      have : u = 0 := by omega
      subst u
      exact .inl ⟨0, Select.nil, rfl⟩
  | cons s ss ih =>
    obtain ⟨t,r,h⟩ := ih (fun i hi => hv i (by simp [hi]))
    simp only [weight,List.map_cons,List.sum_cons]
    exact ⟨_,_, (menuSpan s (hv s (by simp))).add h (fun h g => Select.cons h g)⟩

end Thompson.Matching
