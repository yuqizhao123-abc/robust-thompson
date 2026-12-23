import Thompson.DecompGrammar

/-! Lemma 7 and Proposition 8 as existence theorems for plans. -/
namespace Thompson

/-- Invariants maintained before the possible absorption. -/
structure RawBounds (μ : List Nat) (η : Counts) (ss : List Nat) : Prop where
  one : η.one = 0
  five : η.five = 0
  valid : ∀ s ∈ ss, 2 ≤ s ∧ s ≤ 13
  mass : η.mass + (ss.map B).sum = μ.sum
  pairs : η.four ≤ μ.count 4
  twos : η.four ≤ η.two

theorem Raw.bounds {μ : List Nat} {η : Counts} {ss : List Nat}
    (h : Raw μ η ss) : RawBounds μ η ss := by
  have b4 : B 4 = 8 := rfl
  induction h with
  | nil => constructor <;> simp
  | perm p _ ih => exact ⟨ih.one, ih.five, ih.valid, ih.mass.trans p.sum_nat,
      (p.count_eq 4) ▸ ih.pairs, ih.twos⟩
  | union _ _ ih ik =>
    obtain ⟨o, f, v, m, p, t⟩ := ih
    obtain ⟨o', f', v', m', p', t'⟩ := ik
    constructor
    · simp [o, o']
    · simp [f, f']
    · intro s hs
      exact (List.mem_append.mp hs).elim (v s) (v' s)
    · simp only [Counts.mass_add, List.map_append, List.sum_append_nat]; omega
    · rw [Counts.four_add, List.count_append]; omega
    · rw [Counts.four_add, Counts.two_add]; omega
  | short s lo hi =>
    constructor <;> simp [B, List.sum_replicate_nat, Nat.mul_comm] <;> omega
  | long s u v lo hi =>
    have bs : B s = s*2 := by
      have h2 : s ≠ 2 := by omega
      have h5 : s ≠ 5 := by omega
      simp [B, q, h2, h5]
    constructor
    · rfl
    · rfl
    · intro i hi'
      rcases List.mem_cons.mp hi' with h|h
      · omega
      · obtain ⟨_, _⟩ := List.mem_replicate.mp h; omega
    · simp [bs, b4, List.sum_replicate_nat]; omega
    · simp
    · simp
  | odd t u | pair26 t u =>
    constructor <;> simp [Counts.mass, List.mem_replicate, b4, List.sum_replicate_nat] <;> omega
  | pair44 t r u v =>
    constructor <;> simp [Counts.mass, List.mem_replicate, b4, List.sum_replicate_nat] <;> omega
  | pair22 | pair24 => constructor <;> simp [Counts.mass]

/-- Point budget charged by the residual construction. -/
private def cost (μ : List Nat) : Nat := (μ.map (fun d => min d 12)).sum

private theorem cost_perm {μ ν : List Nat} (p : μ.Perm ν) : cost μ = cost ν :=
  (p.map _).sum_nat

private theorem cost_add (μ ν : List Nat) : cost (μ ++ ν) = cost μ + cost ν := by
  simp [cost]

/-- In small-support mode use only increments of two. Otherwise use as many
increments of eight as possible, so the seed plus small increments costs at
most twelve points. -/
private theorem increments (small : Bool) (a d : Nat) (ha : a ≤ 6) (hd : a ≤ d)
    (hp : a % 2 = d % 2) :
    ∃ t u : Nat, d = a + 2*t + 8*u ∧ (small = true → u = 0) ∧
      (small = false → a + 2*t ≤ min d 12) := by
  cases small with
  | true => exact ⟨(d-a)/2, 0, by omega, by simp, by simp⟩
  | false => exact ⟨((d-a)%8)/2, (d-a)/8, by omega, by simp, by omega⟩

private def Budget (small : Bool) (μ : List Nat) : Prop :=
  ∃ η ss, Raw μ η ss ∧ (small = true → ss = []) ∧ (small = false → η.mass ≤ cost μ)

private theorem Budget.perm {small : Bool} {μ ν : List Nat}
    (p : μ.Perm ν) (h : Budget small μ) : Budget small ν := by
  obtain ⟨η,ss,h,z,c⟩ := h
  exact ⟨η,ss,h.perm p,z,by rw [←cost_perm p]; exact c⟩

private theorem Budget.union {small : Bool} {μ ν : List Nat}
    (h : Budget small μ) (k : Budget small ν) : Budget small (μ ++ ν) := by
  obtain ⟨η,ss,h,z,c⟩ := h
  obtain ⟨θ,ts,k,w,b⟩ := k
  exact ⟨η+θ,ss++ts,h.union k,fun hx => by simp [z hx, w hx],
    fun hx => by rw [Counts.mass_add, cost_add]; exact Nat.add_le_add (c hx) (b hx)⟩

private theorem oddBudget (small : Bool) (d : Nat) (hd : 2 ≤ d) (hp : d % 2 = 1) :
    Budget small [d] := by
  obtain ⟨t,u,eq,z,c⟩ := increments small 3 d (by decide) (by omega) (by omega)
  subst d
  exact ⟨_,_,.odd t u,fun h => by simp [z h],fun h => by
    simp [Counts.mass, cost]; have := c h; omega⟩

private theorem pairBudgetOrdered (small : Bool) (d e : Nat) (hd : 2 ≤ d) (hle : d ≤ e)
    (hp : d % 2 = 0) (hp' : e % 2 = 0) : Budget small [d,e] := by
  by_cases h2 : d = 2
  · subst d
    by_cases e2 : e = 2
    · subst e; exact ⟨_,_,.pair22,by simp,fun _ => by decide⟩
    by_cases e4 : e = 4
    · subst e; exact ⟨_,_,.pair24,by simp,fun _ => by decide⟩
    obtain ⟨t,u,eq,z,c⟩ := increments small 6 e (by decide) (by omega) (by omega)
    subst e
    exact ⟨_,_,.pair26 t u,fun h => by simp [z h],fun h => by
      simp [Counts.mass, cost]; have := c h; omega⟩
  obtain ⟨t,u,eq,z,c⟩ := increments small 4 d (by decide) (by omega) (by omega)
  obtain ⟨r,v,eq',w,b⟩ := increments small 4 e (by decide) (by omega) (by omega)
  subst d e
  exact ⟨_,_,.pair44 t r u v,fun h => by simp [z h, w h],fun h => by
    simp [Counts.mass, cost]; have := c h; have := b h; omega⟩

private theorem pairBudget (small : Bool) (d e : Nat) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hp : d % 2 = 0) (hp' : e % 2 = 0) : Budget small [d,e] := by
  by_cases h : d ≤ e
  · exact pairBudgetOrdered small d e hd h hp hp'
  · exact Budget.perm (.swap _ _ []) (pairBudgetOrdered small e d he (by omega) hp' hp)

private theorem evenPresent {μ : List Nat} (h : μ.sum % 2 ≠ μ.length % 2) :
    ∃ d ∈ μ, d % 2 = 0 := by
  induction μ with
  | nil => simp at h
  | cons d ds ih =>
    by_cases hd : d % 2 = 0
    · exact ⟨d, by simp, hd⟩
    simp at h
    obtain ⟨e,he,hp⟩ := ih (by omega)
    exact ⟨e,List.mem_cons_of_mem _ he,hp⟩

/-- Handle all remaining parts separately or in even pairs. -/
private theorem residual (small : Bool) (μ : List Nat) (h : ∀ d ∈ μ, 2 ≤ d)
    (he : μ.sum % 2 = μ.length % 2) : Budget small μ := by
  match μ with
  | [] => exact ⟨_,_,.nil,by simp,fun _ => by decide⟩
  | d :: ds =>
    have hd := h d (by simp)
    have htail : ∀ e ∈ ds, 2 ≤ e := fun e he => h e (List.mem_cons_of_mem _ he)
    simp at he
    by_cases hp : d % 2 = 1
    · exact (oddBudget small d hd hp).union (residual small ds htail (by omega))
    obtain ⟨e,hem,hep⟩ := evenPresent (μ := ds) (by omega)
    have pe := List.perm_cons_erase hem
    have ps := pe.sum_nat
    have pl := pe.length_eq
    simp at ps pl
    have tail := residual small (ds.erase e)
      (fun f hf => htail f (List.erase_subset hf)) (by omega)
    exact Budget.perm (pe.symm.cons d)
      ((pairBudget small d e hd (htail e hem) (by omega) hep).union tail)
termination_by μ.length
decreasing_by
  · simp
  · simp [List.length_erase_of_mem hem]; omega

/-- Lemma 7. The empty target is permitted. -/
theorem smallPlan (μ : List Nat) (h : ∀ d ∈ μ, 2 ≤ d)
    (he : μ.sum % 2 = μ.length % 2) :
    ∃ η, Plan μ η [] ∧ η.one = 0 ∧ η.five = 0 ∧ η.mass = μ.sum := by
  obtain ⟨η,ss,r,z,_⟩ := residual true μ h he
  obtain rfl := z rfl
  exact ⟨η,.direct r,r.bounds.one,r.bounds.five,by simpa using r.bounds.mass⟩

/-- A block of short cycles or a pair of long cycles that can be removed
without charging the exceptional budget. -/
private def Peel (μ : List Nat) : Prop :=
  ∃ ds ν ss, μ.Perm (ds ++ ν) ∧ Raw ds 0 ss ∧ EvenType ds ∧ 0 < ds.length

private theorem extractRep {μ : List Nat} (s n : Nat) (h : n ≤ μ.count s) :
    ∃ ν, μ.Perm (List.replicate n s ++ ν) := by
  induction n generalizing μ with
  | zero => exact ⟨μ, by simp⟩
  | succ n ih =>
    have hm : s ∈ μ := List.count_pos_iff.mp (by omega)
    obtain ⟨ν,p⟩ := ih (μ := μ.erase s) (by rw [List.count_erase_self]; omega)
    exact ⟨ν, by rw [List.replicate_succ, List.cons_append]
                 exact (List.perm_cons_erase hm).trans (p.cons s)⟩

private theorem shortCap {μ : List Nat} (h : ¬Peel μ) (s : Nat) (lo : 2 ≤ s)
    (hi : s ≤ 5) : μ.count s < q s := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨ν,p⟩ := extractRep s (q s) bad
  apply h
  refine ⟨_,_,_,p,.short s lo hi,?_,?_⟩
  · simp only [EvenType, List.sum_replicate_nat, List.length_replicate, q]
    split <;> omega
  · simp [q]; split <;> decide

/-- Long lengths are indexed by the remainder after subtracting six. -/
private def UniqueLong (μ : List Nat) : Prop :=
  ∀ x y ν, μ.Perm (x::y::ν) → 6 ≤ x → 6 ≤ y → (x-6)%8 ≠ (y-6)%8

private theorem longCap {μ : List Nat} (h : ¬ Peel μ) : UniqueLong μ := by
  intro x y ν hp hx hy he
  apply h
  let s := 6 + (x-6)%8
  let u := (x-6)/8
  let v := (y-6)/8
  have eq : [x,y] = [s + 8*u,s + 8*v] := by
    dsimp [s,u,v]; congr 1 <;> first | omega | congr 1 <;> omega
  refine ⟨[x,y],ν,s :: List.replicate (u+v) 4,hp,?_,?_,by simp⟩
  · rw [eq]; exact .long s u v (by dsimp [s]; omega) (by dsimp [s]; omega)
  · simp [EvenType]; omega

private theorem costCap (μ : List Nat) (h : ∀ d ∈ μ, 2 ≤ d) (hu : UniqueLong μ)
    (res : List Nat) (hr : ∀ d ∈ μ, 6 ≤ d → (d-6)%8 ∈ res) :
    cost μ ≤ 2 * μ.count 2 + 3 * μ.count 3 + 4 * μ.count 4 +
      5 * μ.count 5 + 12 * res.length := by
  induction μ generalizing res with
  | nil => simp [cost]
  | cons d ds ih =>
    have hd := h d (by simp)
    have htail : ∀ e ∈ ds, 2 ≤ e := fun e he => h e (List.mem_cons_of_mem _ he)
    have hut : UniqueLong ds := by
      intro x y ν p hx hy
      have pr : (d::ds).Perm (x::y::d::ν) :=
        ((p.cons d).trans (.swap x d _)).trans ((List.Perm.swap y d _).cons x)
      exact hu x y _ pr hx hy
    have eq : cost (d::ds) = min d 12 + cost ds := by simp [cost]
    rw [eq]
    by_cases hd6 : 6 ≤ d
    · have hm := hr d (by simp) hd6
      have hr' : ∀ e ∈ ds, 6 ≤ e → (e-6)%8 ∈ res.erase ((d-6)%8) := by
        intro e he he6
        have ne := hu d e _ ((List.perm_cons_erase he).cons d) hd6 he6
        exact (List.mem_erase_of_ne (Ne.symm ne)).mpr (hr e (List.mem_cons_of_mem _ he) he6)
      have b := ih htail hut _ hr'
      rw [List.length_erase_of_mem hm] at b
      have hl : 0 < res.length := List.length_pos_of_mem hm
      simp only [List.count_cons]
      omega
    · have b := ih htail hut res (fun e he => hr e (List.mem_cons_of_mem _ he))
      have hd' : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases hd' with rfl|rfl|rfl|rfl <;> simp <;> omega

private theorem cost138 (μ : List Nat) (h : ∀ d ∈ μ, 2 ≤ d) (hp : ¬ Peel μ) :
    cost μ ≤ 138 ∧ μ.count 4 ≤ 1 := by
  have h2 : μ.count 2 < 6 := shortCap hp 2 (by decide) (by decide)
  have h3 : μ.count 3 < 2 := shortCap hp 3 (by decide) (by decide)
  have h4 : μ.count 4 < 2 := shortCap hp 4 (by decide) (by decide)
  have h5 : μ.count 5 < 6 := shortCap hp 5 (by decide) (by decide)
  have b := costCap μ h (longCap hp) (List.range 8)
    (fun _ _ _ => List.mem_range.mpr (by omega))
  rw [List.length_range] at b
  omega

private theorem groupTarget (μ : List Nat) (h : ∀ d ∈ μ, 2 ≤ d)
    (he : μ.sum % 2 = μ.length % 2) :
    ∃ η ss, Raw μ η ss ∧ η.mass ≤ 138 ∧ η.four ≤ 1 := by
  by_cases hp : Peel μ
  · obtain ⟨ds,ν,ss,p,k,ed,hd⟩ := hp
    have hs := p.sum_nat
    have hl := p.length_eq
    rw [List.sum_append_nat] at hs
    rw [List.length_append] at hl
    unfold EvenType at ed
    have hν : ∀ x ∈ ν, 2 ≤ x := fun x hx =>
      h x (p.mem_iff.mpr (List.mem_append.mpr (.inr hx)))
    have hne : ν.sum % 2 = ν.length % 2 := by omega
    have dec : ν.length < μ.length := by omega
    obtain ⟨η,ts,r,b,c⟩ := groupTarget ν hν hne
    exact ⟨η,ss++ts,.perm p.symm (by simpa using k.union r),b,c⟩
  · obtain ⟨b,c⟩ := cost138 μ h hp
    obtain ⟨η,ss,r,_,t⟩ := residual false μ h he
    exact ⟨η,ss,r,Nat.le_trans (t rfl) b,Nat.le_trans r.bounds.pairs c⟩
termination_by μ.length

theorem absorption_bounds {s : Nat} (hs : 2 ≤ s ∧ s ≤ 13) :
    (absorption s).small ∧ (absorption s).mass = 6 + B s ∧ B s ≤ 30 := by
  unfold absorption Counts.small Counts.mass B q
  split <;> split <;> simp <;> omega

/-- The absorbed block must come from the nontrivial target, even if the
target also has many fixed points. -/
private theorem absorbPair (μ : List Nat) (h : ∀ d ∈ μ, 2 ≤ d)
    (he : μ.sum % 2 = μ.length % 2) (hn : 138 < μ.sum) :
    ∃ η ss, Plan μ η ss ∧ η.small ∧ η.mass ≤ 168 ∧
      (∀ s ∈ ss, 2 ≤ s ∧ s ≤ 13) ∧ η.mass + (ss.map B).sum = μ.sum := by
  obtain ⟨η,ss,r,b,c⟩ := groupTarget μ h he
  obtain ⟨o,f,v,m,_,t⟩ := r.bounds
  by_cases z : η.four = 0
  · exact ⟨η,ss,.direct r,⟨o,z,f⟩,by omega,v,m⟩
  cases ss with
  | nil => simp at m; omega
  | cons s ss =>
    have eq : η = ⟨0,(η.two-1)+1,η.three,1,0⟩ := by
      apply Counts.ext <;> simp <;> omega
    have r' : Raw μ ⟨0,(η.two-1)+1,η.three,1,0⟩ (s::ss) := eq ▸ r
    obtain ⟨⟨ao,af,av⟩,am,ab⟩ := absorption_bounds (v s (by simp))
    refine ⟨_,_,.absorb r',?_,?_,fun i hi => v i (List.mem_cons_of_mem _ hi),?_⟩
    · simp [Counts.small,ao,af,av]
    · rw [Counts.mass_add, am]
      simp only [Counts.mass] at b ⊢
      omega
    · simp only [List.map_cons, List.sum_cons] at m
      rw [Counts.mass_add, am]
      simp only [Counts.mass] at m ⊢
      omega

/-- Proposition 8, writing the target as eight times q fixed points followed
by its nontrivial parts. The block list is fixed before any menu choice. -/
theorem largePlan (μ : List Nat) (h : ∀ d ∈ μ, 2 ≤ d)
    (he : μ.sum % 2 = μ.length % 2) (hn : 138 < μ.sum) (q : Nat) :
    ∃ η ss, Plan (List.replicate (8*q) 1 ++ μ) η ss ∧
      η.one = 0 ∧ η.four = 0 ∧ η.five = 0 ∧ η.mass ≤ 168 ∧
      (∀ s ∈ ss, 2 ≤ s ∧ s ≤ 13) ∧ η.mass + (ss.map B).sum = 8*q + μ.sum := by
  obtain ⟨η,ss,p,⟨o,f,v⟩,b,hs,m⟩ := absorbPair μ h he hn
  refine ⟨_,_,.fixed q p,o,f,v,b,?_,?_⟩
  · intro s hmem
    rcases List.mem_append.mp hmem with H|H
    · obtain ⟨_,_⟩ := List.mem_replicate.mp H; omega
    · exact hs s H
  · have b4 : B 4 = 8 := rfl
    simp [List.sum_replicate_nat, b4]; omega

end Thompson
