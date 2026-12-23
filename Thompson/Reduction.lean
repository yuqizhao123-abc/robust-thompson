import Thompson.Matching
import Thompson.Decomp

/-!
# Choosing the source in Theorem 1 (Section 3.3)

Reserving a part of mass at most four shortens a bin of size at least five.
The same operation packs the entire exceptional source in the small case,
and sets aside at most seven places for restored ones in the large case.
-/
namespace Thompson
namespace Reduction

def Reserved (ds : List Nat) (c : Counts) : Prop :=
  ∃ es, Pos es ∧ es.length = ds.length ∧ es.sum + c.mass = ds.sum ∧
    (c.mass = c.one → ones es = ones ds) ∧
    (∀ x, Pack x es → Pack (x+c) ds)

theorem reserveOne (ds : List Nat) (a : Counts) (hp : Pos ds)
    (hn : 4*ds.length < ds.sum) (ha : a.mass ≤ 4) (hs : a.mass = a.one → a.mass ≤ 1) :
    Reserved ds a := by
  induction ds with
  | nil => simp at hn
  | cons d ds ih =>
    have hd := hp d (by simp)
    have hp' : Pos ds := fun i hi => hp i (by simp [hi])
    simp only [List.length_cons,List.sum_cons] at hn
    by_cases hd' : 4 < d
    · refine ⟨(d-a.mass)::ds, ?_, rfl, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · omega
        · exact hp' i h
      · simp only [List.sum_cons]; omega
      · intro h
        have := hs h
        simp [ones, show d-a.mass ≠ 1 by omega, show d ≠ 1 by omega]
      · intro x hx
        cases hx with
        | @cons v w _ _ hv hw =>
          rw [Counts.add_assoc, Counts.add_comm w a, ← Counts.add_assoc]
          exact Pack.cons (by rw [Counts.mass_add]; omega) hw
    · obtain ⟨es,he,hl,hm,ho,hpack⟩ := ih hp' (by omega)
      refine ⟨d::es,?_,by simp [hl],?_,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · exact hd
        · exact he i h
      · simp only [List.sum_cons]; omega
      · intro h
        have eq := ho h
        unfold ones at eq
        simp [ones, List.count_cons, eq]
      · intro x hx
        cases hx with
        | cons hv hw =>
          rw [Counts.add_assoc]
          exact Pack.cons hv (hpack _ hw)

private theorem singlePart (c : Counts) (h5 : c.five = 0) (hc : c ≠ 0) :
    ∃ a b, c = a+b ∧ 0 < a.mass ∧ a.mass ≤ 4 ∧ (a.mass = a.one → a.mass ≤ 1) := by
  rcases c with ⟨f,a,b,c,d⟩
  change d = 0 at h5
  subst d
  cases f with
  | succ f =>
    exact ⟨⟨1,0,0,0,0⟩,⟨f,a,b,c,0⟩,by ext <;> simp [Nat.add_comm],by decide,by decide,by decide⟩
  | zero =>
    cases a with
    | succ a =>
      exact ⟨⟨0,1,0,0,0⟩,⟨0,a,b,c,0⟩,by ext <;> simp [Nat.add_comm],by decide,by decide,by decide⟩
    | zero =>
      cases b with
      | succ b =>
        exact ⟨⟨0,0,1,0,0⟩,⟨0,0,b,c,0⟩,by ext <;> simp [Nat.add_comm],by decide,by decide,by decide⟩
      | zero =>
        cases c with
        | succ c =>
          exact ⟨⟨0,0,0,1,0⟩,⟨0,0,0,c,0⟩,by ext <;> simp [Nat.add_comm],by decide,by decide,by decide⟩
        | zero => exact False.elim (hc rfl)

theorem reserve (ds : List Nat) (c : Counts) (hp : Pos ds)
    (hn : 4*ds.length + c.mass < ds.sum) (h5 : c.five = 0) :
    Reserved ds c := by
  by_cases hz : c = 0
  · subst c
    exact ⟨ds,hp,rfl,by simp,fun _ => rfl,fun _ h => by simpa using h⟩
  obtain ⟨a,b,eq,ha,hm,hs⟩ := singlePart c h5 hz
  rw [eq,Counts.mass_add] at hn
  rw [eq,Counts.five_add] at h5
  obtain ⟨es,he,hl,hme,ho,hpack⟩ := reserveOne ds a hp (by omega) hm hs
  have hlt : b.mass < c.mass := by rw [eq,Counts.mass_add]; omega
  obtain ⟨fs,hf,hfl,hfm,hfo,hfp⟩ := reserve es b he (by omega) (by omega)
  refine ⟨fs,hf,hfl.trans hl,?_,?_,?_⟩
  · rw [eq,Counts.mass_add]; omega
  · intro h
    rw [eq, Counts.mass_add, Counts.one_add] at h
    exact (hfo (by unfold Counts.mass at *; omega)).trans (ho (by unfold Counts.mass at *; omega))
  · intro x hx
    rw [eq,Counts.add_comm a b,← Counts.add_assoc]
    exact hpack _ (hfp _ hx)
termination_by c.mass

theorem fillOnes (ds : List Nat) :
    Pack ⟨ds.sum,0,0,0,0⟩ ds := by
  induction ds with
  | nil => exact Pack.nil
  | cons d ds ih =>
    rw [List.sum_cons]
    exact Pack.cons (a := ⟨d,0,0,0,0⟩) (by simp [Counts.mass]) ih

theorem splitOnes (μ : List Nat) (hp : Pos μ) :
    ∃ ν r, (∀ d ∈ ν, 2 ≤ d) ∧ μ.Perm (ν ++ List.replicate r 1) := by
  induction μ with
  | nil => exact ⟨[],0,by simp,.nil⟩
  | cons m μ ih =>
    have hm := hp m (by simp)
    obtain ⟨ν,r,hn,h⟩ := ih (fun i hi => hp i (by simp [hi]))
    by_cases h1 : m = 1
    · subst m
      exact ⟨ν,r+1,hn,by rw [List.replicate_succ]; exact List.perm_cons_append_cons 1 h⟩
    · refine ⟨m::ν,r,?_,h.cons m⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h'
      · omega
      · exact hn _ h'

end Reduction
open Reduction

/-- The numerical reduction of Theorem 1, with the slack used in its proof.
A plan for the target without the reserved fixed points, a menu selection,
and a packing witness are chosen together. -/
theorem reduction (ds μ : List Nat) (hd : Pos ds) (hp : Pos μ) (he : EvenType μ)
    (hm : ds.sum = μ.sum) (hgap : 4*ds.length+205 ≤ ds.sum) :
    ∃ ν η ss c r, Plan ν η ss ∧ Select ss c ∧ μ.Perm (ν ++ List.replicate r 1) ∧
      Pack ((η+c) + ⟨r,0,0,0,0⟩) ds ∧ (η+c).one ≤ ones ds := by
  obtain ⟨ν,m,hn,hpν⟩ := splitOnes μ hp
  have hsum := hpν.sum_nat
  have hlen := hpν.length_eq
  rw [List.sum_append_nat, List.sum_replicate_nat] at hsum
  rw [List.length_append, List.length_replicate] at hlen
  unfold EvenType at he
  have hev : ν.sum % 2 = ν.length % 2 := by omega
  by_cases small : ν.sum ≤ 138
  · obtain ⟨η,hplan,h1,h5,hη⟩ := smallPlan ν hn hev
    obtain ⟨es,_,_,hes,_,restore⟩ := reserve ds η hd (by omega) h5
    refine ⟨ν,η,[],0,m,hplan,.nil,hpν,?_,by simp [h1]⟩
    have heq : m = es.sum := by omega
    rw [Counts.add_zero, Counts.add_comm, heq]
    exact restore _ (fillOnes es)
  · let k := m/8
    let r := m%8
    have hrem : r ≤ 7 := by unfold r; omega
    have hdiv : m = 8*k+r := by unfold k r; omega
    obtain ⟨η,ss,hplan,h1,h4,h5,hη,hv,hsource⟩ := largePlan ν hn hev (by omega) k
    let a : Counts := ⟨r,0,0,0,0⟩
    have ha : a.mass = r := by simp [a,Counts.mass]
    obtain ⟨es,hpos,hl,hes,ho,restore⟩ := reserve ds a hd (by omega) rfl
    obtain ⟨c,hc,hpack,hones⟩ := matching es η ss hpos ⟨h1,h4,h5⟩ hv
      (by unfold weight; omega) (by omega)
    refine ⟨_,η,ss,c,r,hplan,hc,?_,restore _ hpack,?_⟩
    · apply hpν.trans
      rw [hdiv, ← List.replicate_append_replicate, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · exact Nat.le_of_eq (hones.trans (ho ha))

end Thompson
