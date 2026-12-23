import Thompson.Factor

/-!
# Permutations and products

On the finite set enumerated without repetition by `xs`, a permutation is
a label map whose image list permutes `xs`. Cycles read backwards realize
the inverse, preserving the cycle lengths. Values off the set are immaterial.
-/
namespace Thompson
open List Factor

def HasType (xs : Word) (ds : List Nat) (g : Label) : Prop :=
  ∃ u : Forest, u.flatten.Perm xs ∧ (sizes u).Perm ds ∧ Reads id g u

theorem Reads.perm {t : Forest} {g : Label} (h : Reads id g t) :
    (t.flatten.map g).Perm t.flatten := by
  induction t with
  | nil => exact .nil
  | cons w t ih =>
    have he := ((loop_iff _ _ _).mp (h w (by simp))).2
    rw [map_id] at he
    rw [flatten_cons,map_append,he]
    exact (rot_perm w).append (ih (fun v hv => h v (by simp [hv])))

theorem HasType.perm {xs ds g} (h : HasType xs ds g) : (xs.map g).Perm xs := by
  obtain ⟨t,hp,_,hr⟩ := h
  exact (hp.symm.map g).trans (hr.perm.trans hp)

theorem Reads.mem {t : Forest} {g : Label} (h : Reads id g t) {i : Nat}
    (hi : i ∈ t.flatten) : g i ∈ t.flatten :=
  h.perm.mem_iff.mp (mem_map.mpr ⟨i,hi,rfl⟩)

theorem HasType.mem {xs ds g} (h : HasType xs ds g) {i : Nat}
    (hi : i ∈ xs) : g i ∈ xs :=
  h.perm.mem_iff.mp (mem_map.mpr ⟨i,hi,rfl⟩)

namespace Factor

theorem reverse_read {w : Word} {g h : Label} (hw : Loop id g w)
    (hinv : ∀ i ∈ w, h (g i) = i) : Loop id h (rot w).reverse := by
  obtain ⟨hne,he⟩ := (loop_iff _ _ _).mp hw
  rw [map_id] at he
  have hr : rot (rot w).reverse = w.reverse := by
    cases w <;> simp [rot]
  have hi : (rot w).map h = w := by
    rw [←he,map_map]
    exact (map_eq_map_iff.mpr (show ∀ i ∈ w, (h ∘ g) i = id i from hinv)).trans (map_id _)
  refine (loop_iff _ _ _).mpr ⟨?_,?_⟩
  · rw [←he]
    simpa using hne
  · rw [hr,map_reverse,hi,map_id]

theorem reverse_flat (t : Forest) :
    (t.map (fun w => (rot w).reverse)).flatten.Perm t.flatten := by
  induction t with
  | nil => exact .nil
  | cons w t ih => exact ((List.reverse_perm _).trans (rot_perm w)).append ih

theorem reverse_sizes (t : Forest) :
    sizes (t.map (fun w => (rot w).reverse)) = sizes t := by
  unfold sizes
  rw [map_map]
  apply map_eq_map_iff.mpr
  intro w _
  simp [(rot_perm w).length_eq]

end Factor

/-- A label of type `ds` has an inverse label of the same type. -/
theorem HasType.inverse {xs ds g} (h : HasType xs ds g) (hn : xs.Nodup) :
    ∃ f : Label, HasType xs ds f ∧ (∀ i ∈ xs, f (g i) = i) ∧ (∀ i ∈ xs, g (f i) = i) := by
  have hp := h.perm
  obtain ⟨f,hf⟩ := assign _ _ (hp.symm.nodup hn) hp.length_eq
  have hi : ∀ i ∈ xs, f (g i) = i := by
    rw [map_map] at hf
    exact map_eq_map_iff.mp (hf.trans (map_id _).symm)
  refine ⟨f,?_,hi,?_⟩
  · obtain ⟨t,hs,ht,hr⟩ := h
    refine ⟨_,(reverse_flat t).trans hs,by rw [reverse_sizes]; exact ht,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    exact reverse_read (hr w hw) (fun i hm => hi i (hs.mem_iff.mp (mem_flatten.mpr ⟨w,hw,hm⟩)))
  · intro i hmem
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (hp.mem_iff.mpr hmem)
    rw [hi j hj]

/-- Equation (2), on a fixed target ground set. -/
theorem product_iff (t : Forest) (ds : List Nat) (hn : t.flatten.Nodup)
    (g : Label) (hg : Reads id g t) :
    (∃ x y : Label, HasType t.flatten ds x ∧ HasType t.flatten ds y ∧
      ∀ i ∈ t.flatten, x (y i) = g i) ↔
    (∃ r f : Label, HasType t.flatten ds r ∧ HasType t.flatten ds f ∧
      ∀ i ∈ t.flatten, f i = r (g i)) := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    obtain ⟨r,hr,hi,_⟩ := hx.inverse hn
    exact ⟨r,y,hr,hy,fun i hm => by rw [←h i hm, hi _ (hy.mem hm)]⟩
  · rintro ⟨r,f,hr,hf,h⟩
    obtain ⟨x,hx,hi,_⟩ := hr.inverse hn
    exact ⟨x,f,hx,hf,fun i hm => by rw [h i hm, hi _ (hg.mem hm)]⟩

end Thompson
