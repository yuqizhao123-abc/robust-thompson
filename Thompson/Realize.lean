import Thompson.Decomp
import Thompson.Rules

/-! Interpreting decomposition plans.

A block may carry the two extra cycles of Lemma 12. During interpretation,
postpone every occurrence of the exceptional (2,4) seed. A direct plan
fills all such pairs by Lemma 11. An absorbing plan has exactly one pair
to fill, and assigns it to the first nontrivial block instead.
-/

namespace Thompson

variable {Build : Counts → List Nat → List Nat → Prop}
  {Link : Counts → Nat → List Nat → Prop}

/-- A block assignment with its additional closed target cycles. -/
private inductive Assigned : List Nat → Counts → List Nat → Prop
  | nil : Assigned [] 0 []
  | cons {s ss a b D E} (h : Block s a D) (t : Assigned ss b E) :
      Assigned (s :: ss) (a+b) (D++E)

private theorem assignMenu {ss c} (h : Select ss c) (v : ∀ s ∈ ss, Valid s) :
    Assigned ss c [] := by
  induction h with
  | nil => exact .nil
  | @cons s ss a b m _ ih =>
    exact .cons (.menu (v s (by simp)) m) (ih (fun i hi => v i (List.mem_cons_of_mem _ hi)))

private theorem assignSplit {ss ts c E} (h : Assigned (ss ++ ts) c E) :
    ∃ a b D F, c = a+b ∧ E = D++F ∧ Assigned ss a D ∧ Assigned ts b F := by
  induction ss generalizing c E with
  | nil => exact ⟨0,c,[],E,by simp,by simp,.nil,h⟩
  | cons s ss ih =>
    cases h with
    | @cons _ _ a b D F k t =>
      obtain ⟨x,y,I,J,rfl,rfl,g,q⟩ := ih t
      exact ⟨a+x,y,D++I,J,(Counts.add_assoc _ _ _).symm,
        (List.append_assoc _ _ _).symm,.cons k g,q⟩

private theorem selectSplit {ss ts c} (h : Select (ss ++ ts) c) :
    ∃ a b, c = a+b ∧ Select ss a ∧ Select ts b := by
  induction ss generalizing c with
  | nil => exact ⟨0,c,by simp,.nil,h⟩
  | cons s ss ih =>
    cases h with
    | @cons _ _ a b k t =>
      obtain ⟨x,y,rfl,g,q⟩ := ih t
      exact ⟨a+x,y,(Counts.add_assoc _ _ _).symm,.cons k g,q⟩

private theorem repSum {α : Type} (a : α) (n m : Nat) :
    List.replicate (n+m) a = List.replicate n a ++ List.replicate m a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private theorem interchange (a b c d : List Nat) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm_assoc b c d).append_left a

variable (rules : Rules Build Link)
include rules

private theorem growTwo {a d A D} (h : Build a (d::A) D) (t : Nat) :
    Build (a + ⟨0,t,0,0,0⟩) ((d+2*t)::A) D := by
  induction t with
  | zero =>
    change Build (a+0) _ _
    simpa using h
  | succ t ih =>
    have ce : a + ⟨0,t,0,0,0⟩ + ⟨0,1,0,0,0⟩ = a + ⟨0,t+1,0,0,0⟩ :=
      Counts.add_assoc _ _ _
    have h' := rules.grow ih rules.two
    rw [ce,List.append_nil,show d+2*t+2 = d+2*(t+1) by omega] at h'
    exact h'

private theorem growEight {a d A D u c E} (h : Build a (d::A) D)
    (g : Assigned (List.replicate u 4) c E) :
    Build (a+c) ((d+8*u)::A) (D++E) := by
  induction u generalizing a d D c E with
  | zero =>
    cases g
    simpa using h
  | succ u ih =>
    rw [List.replicate_succ] at g
    cases g with
    | cons k t =>
      have h' := ih (rules.grow h (rules.eight k)) t
      rw [Counts.add_assoc,List.append_assoc,show d+8+8*u = d+8*(u+1) by omega] at h'
      exact h'

private theorem growBoth {a d e D c E} (u v : Nat) (h : Build a [d,e] D)
    (g : Assigned (List.replicate (u+v) 4) c E) :
    Build (a+c) [d+8*u,e+8*v] (D++E) := by
  rw [repSum] at g
  obtain ⟨b,t,F,I,rfl,rfl,k,l⟩ := assignSplit g
  have h₁ := growEight rules h k
  have h₂ := growEight rules (rules.perm h₁ (.swap _ _ []) .rfl) l
  rw [Counts.add_assoc, List.append_assoc] at h₂
  exact rules.perm h₂ (.swap _ _ []) .rfl

private theorem fixedBuild {n c} (h : Select (List.replicate n 4) c) :
    Build c [] (List.replicate (8*n) 1) := by
  induction n generalizing c with
  | zero => cases h; exact rules.nil
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | cons g t =>
      rw [show 8*(n+1) = 8+8*n by omega, repSum]
      exact rules.union (rules.fixed g) (ih t)

omit rules in
private def deferred (k : Nat) : List Nat := (List.replicate k [2,4]).flatten

omit rules in
private theorem deferred_add (a b : Nat) :
    deferred (a+b) = deferred a ++ deferred b := by
  simp only [deferred, repSum, List.flatten_append]

omit rules in
private def rest (η : Counts) : Counts := ⟨0,η.two - η.four,η.three,0,0⟩

omit rules in
private theorem rest_add {η θ : Counts} (h : η.four ≤ η.two) (k : θ.four ≤ θ.two) :
    rest (η+θ) = rest η + rest θ := by
  apply Counts.ext <;> simp [rest]; omega

private theorem fillPairs (k : Nat) :
    Build ⟨0,k,0,k,0⟩ [] (deferred k) := by
  induction k with
  | zero => exact rules.nil
  | succ k ih =>
    rw [show k+1 = 1+k by omega, deferred_add]
    have ce : (⟨0,1,0,1,0⟩ : Counts) + ⟨0,k,0,k,0⟩ = ⟨0,1+k,0,1+k,0⟩ := rfl
    exact ce ▸ rules.union rules.p24 ih

omit rules in
private def Pending (Build : Counts → List Nat → List Nat → Prop)
    (μ : List Nat) (η c : Counts) (E : List Nat) : Prop :=
  ∃ ν : List Nat, μ.Perm (ν ++ deferred η.four) ∧ Build (rest η + c) [] (ν ++ E)

private theorem pendingUnion {μ ν η θ a b D E} (h : Pending Build μ η a D)
    (k : Pending Build ν θ b E) (hy : η.four ≤ η.two) (ht : θ.four ≤ θ.two) :
    Pending Build (μ++ν) (η+θ) (a+b) (D++E) := by
  obtain ⟨ds,p,m⟩ := h
  obtain ⟨ts,r,n⟩ := k
  refine ⟨ds++ts,?_,?_⟩
  · rw [Counts.four_add, deferred_add]
    exact (p.append r).trans (interchange _ _ _ _)
  · rw [rest_add hy ht]
    have ce : rest η + a + (rest θ + b) = rest η + rest θ + (a+b) := by
      apply Counts.ext <;> simp <;> omega
    rw [←ce]
    exact rules.perm (rules.union m n) .rfl (interchange _ _ _ _)

private theorem rawPending {μ η ss c E} (h : Raw μ η ss) (g : Assigned ss c E) :
    Pending Build μ η c E := by
  induction h generalizing c E with
  | nil =>
    cases g
    exact ⟨[],.rfl,rules.nil⟩
  | perm p _ ih =>
    obtain ⟨ν,hp,b⟩ := ih g
    exact ⟨ν,p.symm.trans hp,b⟩
  | union h k ih ik =>
    obtain ⟨a,b,D,F,rfl,rfl,u,v⟩ := assignSplit g
    exact pendingUnion rules (ih u) (ik v) h.bounds.twos k.bounds.twos
  | short s lo hi =>
    cases g with
    | cons m t =>
      cases t
      refine ⟨List.replicate (q s) s,by simp [deferred],?_⟩
      change Build (0+_) [] _
      simpa using rules.short m hi
  | long s u v lo hi =>
    cases g with
    | cons m t =>
      refine ⟨[s+8*u,s+8*v],.rfl,?_⟩
      change Build (0+_) [] _
      rw [Counts.zero_add]
      exact rules.close (growBoth rules u v (rules.long m lo) t)
  | odd t u =>
    refine ⟨[3+2*t+8*u],.rfl,?_⟩
    have h' := rules.close (growEight rules (growTwo rules rules.odd t) g)
    have ce : (⟨0,0,1,0,0⟩ : Counts) + ⟨0,t,0,0,0⟩ = ⟨0,t,1,0,0⟩ := by
      apply Counts.ext <;> simp
    rw [ce] at h'
    simpa [rest] using h'
  | pair22 =>
    cases g
    exact ⟨[2,2],.rfl,rules.p22⟩
  | pair24 =>
    cases g
    exact ⟨[],.rfl,rules.nil⟩
  | pair26 t u =>
    refine ⟨[2,6+2*t+8*u],.rfl,?_⟩
    have h' := rules.close (growEight rules (growTwo rules rules.p26 t) g)
    have h'' := rules.perm h' .rfl (.swap _ _ _)
    have ce : (⟨0,1,2,0,0⟩ : Counts) + ⟨0,t,0,0,0⟩ = ⟨0,1+t,2,0,0⟩ := rfl
    rw [ce] at h''
    simpa [rest] using h''
  | pair44 t r u v =>
    refine ⟨[4+2*t+8*u,4+2*r+8*v],.rfl,?_⟩
    have h₁ := growTwo rules rules.p44 t
    have h₂ := growTwo rules (rules.perm h₁ (.swap _ _ []) .rfl) r
    have h' := rules.close (growBoth rules u v (rules.perm h₂ (.swap _ _ []) .rfl) g)
    have ce : (⟨0,1,2,0,0⟩ : Counts) + ⟨0,t,0,0,0⟩ + ⟨0,r,0,0,0⟩ = ⟨0,1+t+r,2,0,0⟩ := rfl
    rw [ce] at h'
    simpa [rest] using h'

/-- Every selection is realizable by the given permutation rules. -/
theorem realize {ν η ss c} (h : Plan ν η ss) (g : Select ss c) : Build (η+c) [] ν := by
  induction h generalizing c with
  | @direct μ η ss r =>
    obtain ⟨ds,p,b⟩ := rawPending rules r (assignMenu g r.bounds.valid)
    rw [List.append_nil] at b
    have k := rules.union b (fillPairs rules η.four)
    have ce : rest η + c + ⟨0,η.four,0,η.four,0⟩ = η + c := by
      have h1 := r.bounds.one
      have h2 := r.bounds.five
      have h3 := r.bounds.twos
      apply Counts.ext <;> simp [rest] <;> omega
    rw [ce] at k
    exact rules.perm k .rfl p.symm
  | @absorb μ t b s ss r =>
    have v := r.bounds.valid
    have sel := assignMenu g (fun i hi => v i (List.mem_cons_of_mem _ hi))
    have h := Assigned.cons (.absorb (v s (by simp))) sel
    obtain ⟨ds,p,k⟩ := rawPending rules r h
    rw [Counts.add_assoc]
    exact rules.perm k .rfl p.symm
  | @fixed μ η ss q _ ih =>
    obtain ⟨a,b,rfl,h,t⟩ := selectSplit g
    have u := rules.union (fixedBuild rules h) (ih t)
    have ce : a + (η+b) = η + (a+b) := by
      rw [←Counts.add_assoc,Counts.add_comm a η,Counts.add_assoc]
    rw [ce] at u
    exact u

end Thompson
