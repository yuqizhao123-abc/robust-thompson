import Thompson.MatchMenus

/-!
# Matching the prescribed factor type (Proposition 9)

The proof consumes an initial segment of the blocks to supply the singletons.
The remaining blocks have a range of available counts of threes. We compare
this range with the one for the prescribed factor type.
-/
namespace Thompson
namespace Matching

/-- Only the last block used for ones might supply fewer than a quarter of
its mass in ones. The separate case of no ones leaves every block free. -/
theorem reserve (ss : List Nat) (f : Nat) (hv : ∀ s ∈ ss, Valid s) (hn : 4*f ≤ weight ss) :
    ∃ (rest : List Nat) (c : Counts),
      (∀ s ∈ rest, Valid s) ∧
      (∀ x, Select rest x → Select ss (c+x)) ∧
      c.one = f ∧ c.three ≤ f ∧ c.four = 0 ∧ c.five = 0 ∧
      c.mass + weight rest = weight ss ∧ c.mass ≤ 4*f + 30 := by
  induction ss generalizing f with
  | nil =>
    have : weight [] = 0 := rfl
    exact ⟨[], 0, hv, fun x h => by simpa using h, by simp; omega,
      by simp, rfl, rfl, by simp, by simp⟩
  | cons s ss ih =>
    by_cases hzero : f = 0
    · subst f
      exact ⟨s::ss, 0, hv, fun x h => by simpa using h, rfl,
        by simp, rfl, rfl, by simp, by simp⟩
    have hs := hv s (by simp)
    have hv' : ∀ i ∈ ss, Valid i := fun i hi => hv i (by simp [hi])
    have hw : weight (s::ss) = B s + weight ss := by simp [weight]
    have hpos : 0 < B s := by
      unfold Valid at hs
      unfold B q
      split <;> omega
    let j := min f ((B s + 3)/4)
    have hj : 1 ≤ j := by unfold j; omega
    obtain ⟨hl,a,hmenu,ha⟩ := singleton s j hs hj (by unfold j; omega)
    let v : Counts := ⟨j,a,jThrees s j,0,0⟩
    have hm : v.mass = B s := ha
    have ho : v.one = j := rfl
    have ht : v.three ≤ j := hl
    by_cases he : f = j
    · have hbound : B s ≤ 30 := by
        unfold Valid at hs
        unfold B q
        split <;> omega
      exact ⟨ss, v, hv', fun x h => Select.cons hmenu h, ho.trans he.symm, by omega,
        rfl, rfl, by omega, by omega⟩
    have hg : B s ≤ 4*j := by unfold j at *; omega
    obtain ⟨rest,c,hr,htail,hf,hb,hc,hd,hw',hu⟩ := ih (f-j) hv' (by omega)
    refine ⟨rest,v+c,hr,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      rw [Counts.add_assoc]
      exact Select.cons hmenu (htail x hx)
    · rw [Counts.one_add]; unfold j at *; omega
    · rw [Counts.three_add]; unfold j at *; omega
    · rw [Counts.four_add, hc]
    · rw [Counts.five_add, hd]
    · rw [Counts.mass_add]; omega
    · rw [Counts.mass_add]; unfold j at *; omega

variable {P Q : Counts → Prop} {n m w k f b c d lo hi t r : Nat}

theorem agree (h : Fits P n f b c d) (g : Fits Q n f b c d) :
    ∃ x, P x ∧ Q x ∧ x.one = f := by
  obtain ⟨a,hp,ha⟩ := h
  obtain ⟨a',hq,ha'⟩ := g
  have : a' = a := by omega
  subst a'
  exact ⟨_,hp,hq,rfl⟩

/-- The first two inequalities bound the minimum and maximum source counts.
The last inequality ensures room for pairs of fours if we must lower the
number of threes. -/
theorem meet (h : Bins P n k f lo hi) (hs : 4*k < n)
    (hlo : b ≤ hi) (hhi : lo ≤ b+2*r) (hroom : 3*b+6*t+2*k ≤ n+f)
    (hbase : ∀ i, i ≤ t → Fits Q n f (b + 2*(t-i)) (2*i) 0)
    (hup : ∀ i, t ≤ i → i ≤ r → Hit Q n f (b+2*i)) :
    ∃ x, P x ∧ Q x ∧ x.one = f := by
  have ord := h.ordered
  have par := h.parity
  have ⟨_,_,hl⟩ := h.fill lo (by omega) ord rfl
  have ⟨_,_,hb⟩ := hbase 0 (by omega)
  by_cases low : b+2*t < lo
  · -- Increase the threes. A jump can skip the lower endpoint.
    let i := (lo-b)/2
    have ie : b+2*i = lo := by unfold i; omega
    have hh := hup i (by omega) (by omega)
    rw [ie] at hh
    rcases hh with hit | ⟨_,above,extra⟩
    · exact agree (h.fill lo (by omega) ord rfl) hit
    · by_cases flat : lo = hi
      · exact agree (h.five flat hs).2 extra
      · exact agree (h.fill (lo+2) (by omega) (by omega) (by omega)) above
  by_cases high : hi < b+2*t
  · -- Replace two threes and one two by two fours in each of i blocks.
    let i := (b+2*t-hi)/2
    have ie : b+2*(t-i) = hi := by unfold i; omega
    have hh := hbase i (by unfold i; omega)
    rw [ie] at hh
    exact agree (h.fours (2*i) (by unfold i; omega)) hh
  · exact agree (h.fill (b+2*t) (by omega) (by omega) (by omega)) (hbase 0 (by omega))

end Matching
open Matching

/-- Proposition 9. The selected source and the prescribed parts together
can be grouped into the bins `ds`, preserving the exact singleton count. -/
theorem matching (ds : List Nat) (η : Counts) (ss : List Nat)
    (hp : Pos ds) (he : η.small) (hv : ∀ s ∈ ss, Valid s)
    (hm : η.mass + weight ss = ds.sum) (hs : 4*ds.length + η.mass + 30 ≤ ds.sum) :
    ∃ c, Select ss c ∧ Pack (η+c) ds ∧ (η+c).one = ones ds := by
  obtain ⟨lo,hi,h⟩ := bins ds hp
  have hshort := h.short
  have hupper := h.upper
  obtain ⟨rest,c,hr,hc,hf,hb,h4,h5,hw,hu⟩ := reserve ss (ones ds) hv (by omega)
  obtain ⟨t,r,g⟩ := span rest hr
  have hmin := g.minimum
  have hcap := g.capacity
  obtain ⟨hη,hη4,hη5⟩ := he
  have hηm : 3*η.three ≤ η.mass := by unfold Counts.mass; omega
  have hcm : ones ds + 3*c.three ≤ c.mass := by unfold Counts.mass; omega
  let S := fun x => x = η+c
  let Q := fun x => ∃ y, Select ss y ∧ x = η+y
  have fixed : Fits S (η.mass+c.mass) (ones ds) (η.three+c.three) 0 0 := by
    refine ⟨η.two+c.two, ?_, ?_⟩
    · unfold S; ext <;> simp [hη,hη4,hη5,hf,h4,h5]
    · unfold Counts.mass
      omega
  have join : ∀ {x y}, S x → Select rest y → Q (x+y) := by
    rintro x y rfl hy
    exact ⟨_,hc y hy, Counts.add_assoc _ _ _⟩
  have hsum : η.mass+c.mass+weight rest = ds.sum := by omega
  obtain ⟨_,hx,⟨y,hy,rfl⟩,ho⟩ := meet (Q := Q) (t := t) (r := r) (b := η.three+c.three)
    h (by omega) (by omega) (by omega) (by omega)
    (fun i hi => fixed.add (g.change i hi) join hsum rfl rfl (by omega) rfl)
    (fun i hl hu => (g.supply i hl hu).add_left fixed join hsum rfl rfl)
  exact ⟨y,hy,hx,ho⟩

end Thompson
