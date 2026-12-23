import Thompson.Words

/-!
# From cycle lists to factorizations on a specified ground set

We interpret the two factor forests as successor maps, then transfer them
by a bijection matching the cycles of a prescribed target. The labels are
natural numbers, and the finite ground set consists of those in the target.
-/
namespace Thompson
namespace Factor

open List

/-- A partial assignment on distinct keys extends to a total label map. -/
theorem assign (xs ys : Word) (hn : xs.Nodup) (hl : xs.length = ys.length) :
    ∃ g : Label, xs.map g = ys := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa using hl.symm
    exact ⟨id, by simp [this]⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨hx,hxs⟩ := nodup_cons.mp hn
      obtain ⟨g,hg⟩ := ih ys hxs (by simpa using hl)
      let f := fun i => if i = x then y else g i
      have h : xs.map f = xs.map g := by
        apply map_eq_map_iff.mpr
        intro i hi
        simp [f, show i ≠ x by rintro rfl; exact hx hi]
      exact ⟨f, by rw [map_cons, h, hg]; simp [f]⟩

/-- Reorder the cycles to agree with a prescribed ordering of their sizes. -/
theorem align {xs ys : List Nat} (h : xs.Perm ys) (t : Forest) (ht : sizes t = xs) :
    ∃ t' : Forest, t.Perm t' ∧ sizes t' = ys := by
  induction h generalizing t with
  | nil =>
    have : t = [] := by simpa [sizes] using ht
    exact ⟨[], by simp [this], rfl⟩
  | cons a h ih =>
    cases t with
    | nil => simp [sizes] at ht
    | cons w t =>
      simp only [sizes,map_cons,cons.injEq] at ht
      obtain ⟨u,hu,h'⟩ := ih t ht.2
      exact ⟨w::u,hu.cons w,by simp only [sizes,map_cons,ht.1]; exact congrArg (List.cons a) h'⟩
  | swap a b l =>
    match t with
    | [] | [_] => simp [sizes] at ht
    | w::v::t =>
      simp only [sizes,map_cons,cons.injEq] at ht
      exact ⟨v::w::t, .swap _ _ _, by simp [sizes,ht.1,ht.2.1,ht.2.2]⟩
  | trans _ _ ih ik =>
    obtain ⟨v,hv,he⟩ := ih t ht
    obtain ⟨u,hu,h'⟩ := ik v he
    exact ⟨u,hv.trans hu,h'⟩

theorem forest_eq {s t : Forest} (hl : sizes s = sizes t) (hf : s.flatten = t.flatten) :
    s = t := by
  induction s generalizing t with
  | nil => simpa [sizes] using hl
  | cons w s ih =>
    cases t with
    | nil => simp [sizes] at hl
    | cons v t =>
      simp only [sizes,map_cons,cons.injEq] at hl
      obtain ⟨hw,hs⟩ := append_inj hf hl.1
      rw [hw, ih hl.2 hs]

theorem sizes_map (s : Forest) (σ : Label) : sizes (s.map (map σ)) = sizes s := by
  induction s <;> simp_all [sizes]

theorem identify (s t : Forest) (hs : s.flatten.Nodup) (ht : t.flatten.Nodup)
    (h : (sizes s).Perm (sizes t)) :
    ∃ σ τ : Label, (s.map (map σ)).Perm t ∧ ∀ i ∈ s.flatten, τ (σ i) = i := by
  obtain ⟨v,hv,he⟩ := align h.symm t rfl
  have hl : s.flatten.length = v.flatten.length := by
    rw [length_flatten,length_flatten]
    exact congrArg sum he.symm
  obtain ⟨σ,hσ⟩ := assign _ _ hs hl
  obtain ⟨τ,hτ⟩ := assign _ _ (hv.flatten.nodup ht) hl.symm
  refine ⟨σ,τ,?_,?_⟩
  · have eq : s.map (map σ) = v := forest_eq ((sizes_map s σ).trans he.symm)
      (map_flatten.symm.trans hσ)
    rw [eq]; exact hv.symm
  · have hση : s.flatten.map (τ ∘ σ) = s.flatten.map id := by
      rw [←map_map,hσ,hτ,map_id]
    exact map_eq_map_iff.mp hση

/-- Cyclic shift in one-line notation. -/
def rot : Word → Word
  | [] => []
  | x::xs => xs ++ [x]

theorem rot_perm (w : Word) : (rot w).Perm w := by
  cases w with
  | nil => exact .nil
  | cons x xs => exact List.perm_append_comm (l₂ := [x])

theorem rot_map (w : Word) (σ : Label) : rot (w.map σ) = (rot w).map σ := by
  cases w <;> simp [rot]

theorem arc_iff (r f : Label) (a b : Nat) (w : Word) :
    Arc r f a w b ↔ a :: w.map f = w.map r ++ [b] := by
  induction w generalizing a with
  | nil => simp [Arc]
  | cons x xs ih => simp [Arc,ih]

theorem loop_iff (r f : Label) (w : Word) :
    Loop r f w ↔ w ≠ [] ∧ w.map f = (rot w).map r := by
  cases w with
  | nil => simp [Loop]
  | cons x xs => simp [Loop,arc_iff,rot]

theorem reads_of_flat {s : Forest} {g : Label} (hs : ∀ w ∈ s, w ≠ [])
    (h : s.flatten.map g = (s.map rot).flatten) : Reads id g s := by
  induction s with
  | nil => simp [Reads]
  | cons w s ih =>
    simp only [flatten_cons,map_append,map_cons] at h
    obtain ⟨hw,hr⟩ := append_inj h ((length_map g).trans (rot_perm w).length_eq.symm)
    intro v hv
    rcases mem_cons.mp hv with rfl | hv
    · exact (loop_iff _ _ _).mpr ⟨hs _ (by simp),by simpa using hw⟩
    · exact ih (fun u hu => hs u (by simp [hu])) hr v hv

theorem read_exists (s : Forest) (hn : s.flatten.Nodup) (hs : ∀ w ∈ s, w ≠ []) :
    ∃ g : Label, Reads id g s := by
  have hp : (s.map rot).flatten.Perm s.flatten := by
    clear hs hn
    induction s with
    | nil => exact .nil
    | cons w s ih => exact (rot_perm w).append ih
  obtain ⟨g,hg⟩ := assign _ _ hn hp.length_eq.symm
  exact ⟨g,reads_of_flat hs hg⟩

theorem reads_map {s : Forest} (σ : Label) {r f r' f' : Label} (h : Reads r f s)
    (hr : ∀ x ∈ s.flatten, r' (σ x) = σ (r x))
    (hf : ∀ x ∈ s.flatten, f' (σ x) = σ (f x)) :
    Reads r' f' (s.map (map σ)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
  obtain ⟨hpos,he⟩ := (loop_iff _ _ _).mp (h v hv)
  have h1 : (v.map σ).map f' = (v.map f).map σ := by
    rw [map_map,map_map]
    exact map_eq_map_iff.mpr (fun x hx => hf x (mem_flatten.mpr ⟨v,hv,hx⟩))
  have h2 : ((rot v).map σ).map r' = ((rot v).map r).map σ := by
    rw [map_map,map_map]
    exact map_eq_map_iff.mpr
      (fun x hx => hr x (mem_flatten.mpr ⟨v,hv,(rot_perm v).mem_iff.mp hx⟩))
  exact (loop_iff _ _ _).mpr ⟨by simpa using hpos,by rw [h1,he,rot_map,h2]⟩

theorem compose {r f g : Label} {s : Forest} (h : Reads r f s) (hg : Reads id g s) :
    ∀ x ∈ s.flatten, f x = r (g x) := by
  intro x hx
  obtain ⟨w,hw,hx⟩ := mem_flatten.mp hx
  have eq : w.map f = w.map (r ∘ g) := by
    rw [←map_map,((loop_iff _ _ _).mp (hg w hw)).2,map_id]
    exact ((loop_iff _ _ _).mp (h w hw)).2
  exact map_eq_map_iff.mp eq x hx

theorem same_sizes {s : Pieces} (hm : Marked s) : sizes (blue s) = sizes (red s) := by
  unfold sizes blue red
  rw [map_map,map_map]
  exact map_eq_map_iff.mpr (fun p hp => (hm p hp).2.1.symm)

end Factor
open Factor List

/-- Transfer the two factors to the given target cycles, with the chosen
labels. The final equation reads `R⁻¹ F = g` on the finite ground set. -/
theorem factor {ds μ : List Nat} (h : Square ds μ) (t : Forest) (ht : (sizes t).Perm μ)
    (hn : t.flatten.Nodup) (g : Label) (hg : Reads id g t) :
    ∃ (r f : Label) (u v : Forest), u.flatten.Perm t.flatten ∧ v.flatten.Perm t.flatten ∧
      (sizes u).Perm ds ∧ (sizes v).Perm ds ∧ Reads id r u ∧ Reads id f v ∧
      ∀ x ∈ t.flatten, f x = r (g x) := by
  obtain ⟨s,k,hr,hb,hk,hm,hds,hμ,H⟩ := h
  obtain ⟨σ,τ,hστ,hinv⟩ := identify k t (hk.symm.nodup hr) hn (hμ.trans ht.symm)
  obtain ⟨r,hr'⟩ := read_exists (red s) hr (by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hw
    exact List.ne_nil_of_length_pos (hm p hp).1)
  obtain ⟨f,hf'⟩ := read_exists (blue s) (hb.symm.nodup hr) (by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hw
    have h := hm p hp
    exact List.ne_nil_of_length_pos (h.2.1 ▸ h.1))
  let R := σ ∘ r ∘ τ
  let F := σ ∘ f ∘ τ
  have H₁ : ∀ x ∈ k.flatten, R (σ x) = σ (r x) := fun x hx => by simp [R,hinv _ hx]
  have H₂ : ∀ x ∈ k.flatten, F (σ x) = σ (f x) := fun x hx => by simp [F,hinv _ hx]
  have htarg := reads_map σ (H r f hr' hf') H₁ H₂
  have hrP := hk.symm
  have hfP := hb.trans hrP
  refine ⟨R,F,(red s).map (map σ),(blue s).map (map σ),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←map_flatten]
    exact (hrP.map σ).trans (by rw [map_flatten]; exact hστ.flatten)
  · rw [←map_flatten]
    exact (hfP.map σ).trans (by rw [map_flatten]; exact hστ.flatten)
  · rw [sizes_map]; exact hds
  · rw [sizes_map,same_sizes hm]; exact hds
  · exact reads_map σ hr' (fun _ _ => rfl) (fun x hx => H₁ x (hrP.mem_iff.mp hx))
  · exact reads_map σ hf' (fun _ _ => rfl) (fun x hx => H₂ x (hfP.mem_iff.mp hx))
  · exact compose (fun w hw => htarg w (hστ.mem_iff.mpr hw)) hg

end Thompson
