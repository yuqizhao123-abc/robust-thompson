import Thompson.Basic

/-!
# Refinements and counts of threes (Section 5.1)

The proof records exactly the part of Lemma 13 needed for Proposition 9.
A predicate on counts describes either what a list of bins can accept, or
what a list of blocks can supply. Their common mass determines the number
of twos once we fix the four other counts.
-/
namespace Thompson.Matching

def Fits (P : Counts → Prop) (n f b c d : Nat) : Prop :=
  ∃ a, P ⟨f,a,b,c,d⟩ ∧ f + 2*a + 3*b + 4*c + 5*d = n

variable {P Q R : Counts → Prop}
    {n f b c d n' f' b' c' d' N F B₀ C D : Nat}

theorem Fits.add (h : Fits P n f b c d) (h' : Fits Q n' f' b' c' d')
    (join : ∀ {x y}, P x → Q y → R (x+y))
    (hn : n+n' = N) (hf : f+f' = F) (hb : b+b' = B₀)
    (hc : c+c' = C) (hd : d+d' = D) : Fits R N F B₀ C D := by
  rcases h with ⟨a, hp, hm⟩
  rcases h' with ⟨a', hq, hm'⟩
  subst N F B₀ C D
  exact ⟨a+a', join hp hq, by omega⟩

/-- The upper endpoint also allows paired twos to be replaced by fours.
The last field describes the degenerate interval where we need a five. -/
structure Bins (P : Counts → Prop) (n k f lo hi : Nat) : Prop where
  short : f+lo ≤ k
  ordered : lo ≤ hi
  parity : lo%2 = hi%2
  upper : n + 3*f ≤ 4*k + 3*hi
  fill : ∀ b, lo ≤ b → b ≤ hi → b%2 = lo%2 → Fits P n f b 0 0
  fours : ∀ c, 2*c + 2*k + 3*hi ≤ n+f → Fits P n f hi c 0
  five : lo = hi → 4*k < n → 0 < lo ∧ Fits P n f (lo-1) 0 1

theorem single (m : Nat) (hm : 0 < m) :
    ∃ lo hi, Bins (fun x => x.mass = m) m 1 (if m = 1 then 1 else 0) lo hi := by
  by_cases h : m = 1
  · subst m
    refine ⟨0, 0, by decide, by decide, rfl, by decide, ?_, ?_, ?_⟩
    · intro b hl hh _
      have : b = 0 := by omega
      subst b
      exact ⟨0, rfl, rfl⟩
    · intro c h
      simp at h
      have : c = 0 := by omega
      subst c
      exact ⟨0, rfl, rfl⟩
    · intro _ h
      omega
  simp only [if_neg h]
  let lo := m%2
  let hi := lo + 2*((m - 3*lo)/6)
  have low : 3*lo ≤ m := by unfold lo; omega
  have high : 3*hi ≤ m := by unfold hi; omega
  have hpar : m%2 = hi%2 := by unfold hi lo; omega
  refine ⟨lo, hi, ?_, ?_, by unfold lo; omega, ?_, ?_, ?_, ?_⟩
  · unfold lo; omega
  · unfold hi; omega
  · unfold hi lo; omega
  · intro b _ hu he
    unfold lo at he
    exact ⟨(m-3*b)/2, by simp only [Counts.mass]; omega, by omega⟩
  · intro c hc
    exact ⟨(m-3*hi-4*c)/2, by simp only [Counts.mass]; omega, by omega⟩
  · intro he hbig
    unfold hi lo at he
    have hl : lo = 1 := by unfold lo; omega
    exact ⟨by omega, (m-5)/2, by simp only [Counts.mass]; unfold lo at *; omega,
      by unfold lo at *; omega⟩

theorem Bins.add {k k' lo lo' hi hi' : Nat}
    (h : Bins P n k f lo hi) (h' : Bins Q n' k' f' lo' hi')
    (join : ∀ {x y}, P x → Q y → R (x+y)) :
    Bins R (n+n') (k+k') (f+f') (lo+lo') (hi+hi') := by
  have ord := h.ordered
  have ord' := h'.ordered
  have par := h.parity
  have par' := h'.parity
  refine ⟨?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have := h.short
    have := h'.short
    omega
  · have := h.upper
    have := h'.upper
    omega
  · intro b hl hh he
    by_cases hb : b ≤ hi + lo'
    · exact (h.fill (b-lo') (by omega) (by omega) (by omega)).add
        (h'.fill lo' (by omega) (by omega) rfl) join rfl rfl (by omega) rfl rfl
    · exact (h.fill hi (by omega) (by omega) par.symm).add
        (h'.fill (b-hi) (by omega) (by omega) (by omega)) join rfl rfl (by omega) rfl rfl
  · intro c hc
    by_cases hzero : c = 0
    · subst c
      exact (h.fill hi ord (by omega) par.symm).add
        (h'.fill hi' ord' (by omega) par'.symm) join rfl rfl rfl rfl rfl
    let m := (n+f-2*k-3*hi)/2
    by_cases hm : c ≤ m
    · exact (h.fours c (by unfold m at hm; omega)).add
        (h'.fill hi' (by omega) (by omega) par'.symm) join rfl rfl rfl rfl rfl
    · have ⟨a, _, ha⟩ := h.fill hi ord (by omega) par.symm
      have hm' : Fits P n f hi m 0 := by
        by_cases hz : m = 0
        · rw [hz]; exact h.fill hi ord (by omega) par.symm
        · exact h.fours m (by unfold m at hz ⊢; omega)
      exact hm'.add
        (h'.fours (c-m) (by unfold m at hm ⊢; omega)) join rfl rfl rfl (by omega) rfl
  · intro he hbig
    by_cases hn : 4*k < n
    · have ⟨hl,hf⟩ := h.five (by omega) hn
      exact ⟨by omega, hf.add (h'.fill lo' (by omega) ord' rfl)
        join rfl rfl (by omega) rfl rfl⟩
    · have ⟨hl,hf⟩ := h'.five (by omega) (by omega)
      exact ⟨by omega, (h.fill lo (by omega) ord rfl).add hf
        join rfl rfl (by omega) rfl rfl⟩

theorem bins (ds : List Nat) (hd : Pos ds) :
    ∃ lo hi, Bins (fun x => Pack x ds) ds.sum ds.length (ones ds) lo hi := by
  induction ds with
  | nil =>
    simp only [List.sum_nil, List.length_nil, ones, List.count_nil]
    refine ⟨0,0, by decide, by decide, rfl, by decide, ?_, ?_, ?_⟩
    · intro b _ hb _
      have : b = 0 := by omega
      subst b
      exact ⟨0, Pack.nil, rfl⟩
    · intro c hc
      have : c = 0 := by omega
      subst c
      exact ⟨0, Pack.nil, rfl⟩
    · intro _ h
      omega
  | cons m ds ih =>
    obtain ⟨lo,hi,h⟩ := single m (hd m (by simp))
    obtain ⟨lo',hi',h'⟩ := ih (fun d hm => hd d (by simp [hm]))
    refine ⟨lo+lo',hi+hi', ?_⟩
    have htot := h.add (R := fun x => Pack x (m::ds)) h' (fun hm hp => Pack.cons hm hp)
    simpa [ones, List.count_cons, Nat.add_comm] using htot

end Thompson.Matching
