import Thompson.Join
import Thompson.Data.Initial
import Thompson.Data.Block2
import Thompson.Data.Block3
import Thompson.Data.Block4
import Thompson.Data.Block5
import Thompson.Data.Block6
import Thompson.Data.Block7
import Thompson.Data.Block8
import Thompson.Data.Block9
import Thompson.Data.Block10
import Thompson.Data.Block11
import Thompson.Data.Block12
import Thompson.Data.Block13

/-! Complete case split for the menus of Lemma 14, including Lemma 12. -/
namespace Thompson
open Seeds
namespace Catalogue

theorem menu2 {c} (h : Menu 2 c) :
    Build c [] (List.replicate (q 2) 2) := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 3 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact L14_2_j1_active
    · exact L14_2_j2_active
    · exact L14_2_j3_active
  | regular b hlo hhi he hskip =>
    change 0 ≤ b at hlo
    change b ≤ 4 at hhi
    have := hskip rfl
    have : b = 0 ∨ b = 4 := by omega
    rcases this with rfl | rfl
    · exact L14_2_b0_active
    · exact L14_2_b4_active
  | fours hs => omega
  | five hs => exact L14_2_extra_active

theorem menu3 {c} (h : Menu 3 c) :
    Build c [] (List.replicate (q 3) 3) := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 2 at hm
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · exact L14_3_j1_active
    · exact L14_3_j2_active
  | regular b hlo hhi he hskip =>
    change 0 ≤ b at hlo
    change b ≤ 2 at hhi
    have : b = 0 ∨ b = 2 := by omega
    rcases this with rfl | rfl
    · exact L14_3_b0_active
    · exact L14_3_b2_active
  | fours hs => omega
  | five hs => omega

theorem menu4 {c} (h : Menu 4 c) :
    Build c [] (List.replicate (q 4) 4) ∧ Link c 8 [] ∧ Build c [] (List.replicate 8 1) := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 2 at hm
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · exact ⟨L14_4_j1_active,L14_4_j1_link,L14_4_j1_fixed⟩
    · exact ⟨L14_4_j2_active,L14_4_j2_link,L14_4_j2_fixed⟩
  | regular b hlo hhi he hskip =>
    change 0 ≤ b at hlo
    change b ≤ 2 at hhi
    have : b = 0 ∨ b = 2 := by omega
    rcases this with rfl | rfl
    · exact ⟨L14_4_b0_active,L14_4_b0_link,L14_4_b0_fixed⟩
    · exact ⟨L14_4_b2_active,L14_4_b2_link,L14_4_b2_fixed⟩
  | fours hs => omega
  | five hs => omega

theorem menu5 {c} (h : Menu 5 c) :
    Build c [] (List.replicate (q 5) 5) := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 8 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact L14_5_j1_active
    · exact L14_5_j2_active
    · exact L14_5_j3_active
    · exact L14_5_j4_active
    · exact L14_5_j5_active
    · exact L14_5_j6_active
    · exact L14_5_j7_active
    · exact L14_5_j8_active
  | regular b hlo hhi he hskip =>
    change 0 ≤ b at hlo
    change b ≤ 8 at hhi
    have : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact L14_5_b0_active
    · exact L14_5_b2_active
    · exact L14_5_b4_active
    · exact L14_5_b6_active
    · exact L14_5_b8_active
  | fours hs => omega
  | five hs => omega

theorem menu6 {c} (h : Menu 6 c) :
    Build c [6,6] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 3 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact L14_6_j1_active
    · exact L14_6_j2_active
    · exact L14_6_j3_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 4 at hhi
    have : b = 2 ∨ b = 4 := by omega
    rcases this with rfl | rfl
    · exact L14_6_b2_active
    · exact L14_6_b4_active
  | fours hs => exact L14_6_extra_active
  | five hs => omega

theorem menu7 {c} (h : Menu 7 c) :
    Build c [7,7] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 4 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact L14_7_j1_active
    · exact L14_7_j2_active
    · exact L14_7_j3_active
    · exact L14_7_j4_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 4 at hhi
    have : b = 2 ∨ b = 4 := by omega
    rcases this with rfl | rfl
    · exact L14_7_b2_active
    · exact L14_7_b4_active
  | fours hs => exact L14_7_extra_active
  | five hs => omega

theorem menu8 {c} (h : Menu 8 c) :
    Build c [8,8] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 4 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact L14_8_j1_active
    · exact L14_8_j2_active
    · exact L14_8_j3_active
    · exact L14_8_j4_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 4 at hhi
    have : b = 2 ∨ b = 4 := by omega
    rcases this with rfl | rfl
    · exact L14_8_b2_active
    · exact L14_8_b4_active
  | fours hs => exact L14_8_extra_active
  | five hs => omega

theorem menu9 {c} (h : Menu 9 c) :
    Build c [9,9] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 5 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact L14_9_j1_active
    · exact L14_9_j2_active
    · exact L14_9_j3_active
    · exact L14_9_j4_active
    · exact L14_9_j5_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 6 at hhi
    have : b = 2 ∨ b = 4 ∨ b = 6 := by omega
    rcases this with rfl | rfl | rfl
    · exact L14_9_b2_active
    · exact L14_9_b4_active
    · exact L14_9_b6_active
  | fours hs => exact L14_9_extra_active
  | five hs => omega

theorem menu10 {c} (h : Menu 10 c) :
    Build c [10,10] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 5 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact L14_10_j1_active
    · exact L14_10_j2_active
    · exact L14_10_j3_active
    · exact L14_10_j4_active
    · exact L14_10_j5_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 6 at hhi
    have : b = 2 ∨ b = 4 ∨ b = 6 := by omega
    rcases this with rfl | rfl | rfl
    · exact L14_10_b2_active
    · exact L14_10_b4_active
    · exact L14_10_b6_active
  | fours hs => exact L14_10_extra_active
  | five hs => omega

theorem menu11 {c} (h : Menu 11 c) :
    Build c [11,11] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 6 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact L14_11_j1_active
    · exact L14_11_j2_active
    · exact L14_11_j3_active
    · exact L14_11_j4_active
    · exact L14_11_j5_active
    · exact L14_11_j6_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 6 at hhi
    have : b = 2 ∨ b = 4 ∨ b = 6 := by omega
    rcases this with rfl | rfl | rfl
    · exact L14_11_b2_active
    · exact L14_11_b4_active
    · exact L14_11_b6_active
  | fours hs => exact L14_11_extra_active
  | five hs => omega

theorem menu12 {c} (h : Menu 12 c) :
    Build c [12,12] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 6 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact L14_12_j1_active
    · exact L14_12_j2_active
    · exact L14_12_j3_active
    · exact L14_12_j4_active
    · exact L14_12_j5_active
    · exact L14_12_j6_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 8 at hhi
    have : b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact L14_12_b2_active
    · exact L14_12_b4_active
    · exact L14_12_b6_active
    · exact L14_12_b8_active
  | fours hs => exact L14_12_extra_active
  | five hs => omega

theorem menu13 {c} (h : Menu 13 c) :
    Build c [13,13] [] := by
  cases h with
  | singleton j hj hm =>
    change j ≤ 7 at hm
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact L14_13_j1_active
    · exact L14_13_j2_active
    · exact L14_13_j3_active
    · exact L14_13_j4_active
    · exact L14_13_j5_active
    · exact L14_13_j6_active
    · exact L14_13_j7_active
  | regular b hlo hhi he hskip =>
    change 2 ≤ b at hlo
    change b ≤ 8 at hhi
    have : b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact L14_13_b2_active
    · exact L14_13_b4_active
    · exact L14_13_b6_active
    · exact L14_13_b8_active
  | fours hs => exact L14_13_extra_active
  | five hs => omega

theorem short {s c D} (h : Block s c D) (hb : s ≤ 5) :
    Build c [] (List.replicate (q s) s ++ D) := by
  cases h with
  | menu v m =>
    unfold Valid at v
    have : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact (menu2 m)
    · exact (menu3 m)
    · exact (menu4 m).1
    · exact (menu5 m)
  | absorb v =>
    unfold Valid at v
    have : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact L12_2_active
    · exact L12_3_active
    · exact L12_4_active
    · exact L12_5_active
theorem long {s c D} (h : Block s c D) (hb : 6 ≤ s) :
    Build c [s,s] D := by
  cases h with
  | menu v m =>
    unfold Valid at v
    have : s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (menu6 m)
    · exact (menu7 m)
    · exact (menu8 m)
    · exact (menu9 m)
    · exact (menu10 m)
    · exact (menu11 m)
    · exact (menu12 m)
    · exact (menu13 m)
  | absorb v =>
    unfold Valid at v
    have : s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact L12_6_active
    · exact L12_7_active
    · exact L12_8_active
    · exact L12_9_active
    · exact L12_10_active
    · exact L12_11_active
    · exact L12_12_active
    · exact L12_13_active

theorem eight {c D} (h : Block 4 c D) : Link c 8 D := by
  cases h with
  | menu _ m => exact (menu4 m).2.1
  | absorb _ => exact L12_4_link

end Catalogue

/-- All realization rules are proved in the concrete cycle model. -/
theorem rules : Rules Build Link where
  nil := OpenProof.empty
  union := OpenProof.disjoint
  perm := OpenProof.reorder
  close := OpenProof.close
  grow := OpenProof.grow
  short := Catalogue.short
  long := Catalogue.long
  eight := Catalogue.eight
  fixed := fun m => (Catalogue.menu4 m).2.2
  two := L10_1_link
  odd := L11_3_active
  p22 := L11_2_2_active
  p24 := L11_2_4_active
  p26 := L11_2_6_active
  p44 := L11_4_4_active

end Thompson
