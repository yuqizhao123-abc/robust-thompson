import Thompson.Cycles

/-!
# Uniqueness of cycle type

A cycle starting at a fixed label is uniquely determined by following
successors up to its first return. Match that cycle and remove it from
the two readings, then continue on the remaining labels.
-/
namespace Thompson
open List
namespace Cycles
private theorem path {g : Label} {a b : Nat} {w v : Word}
    (hw : Arc id g a w b) (hv : Arc id g a v b) (nw : b ∉ w) (nv : b ∉ v) :
    w = v := by
  induction w generalizing a v with
  | nil =>
    cases v with
    | nil => rfl
    | cons y ys =>
      simp only [Arc,id_eq] at hw hv
      exact False.elim (nv (mem_cons.mpr (.inl (hw.symm.trans hv.1))))
  | cons x xs ih =>
    cases v with
    | nil =>
      simp only [Arc,id_eq] at hw hv
      exact False.elim (nw (mem_cons.mpr (.inl (hv.symm.trans hw.1))))
    | cons y ys =>
      simp only [Arc,id_eq] at hw hv
      have he : x = y := hw.1.symm.trans hv.1
      subst y
      simp only [mem_cons,not_or] at nw nv
      exact congrArg (List.cons x) (ih hw.2 hv.2 nw.2 nv.2)

theorem unique {u v : Forest} {g : Label} (hu : Reads id g u) (hv : Reads id g v)
    (he : u.flatten.Perm v.flatten) (hn : u.flatten.Nodup) : (sizes u).Perm (sizes v) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .nil
    | cons w v =>
      have hp := ((Factor.loop_iff _ _ _).mp (hv w (by simp))).1
      have := he.length_eq
      simp at this
      exact False.elim (hp (List.length_eq_zero_iff.mp (by omega)))
  | cons w u ih =>
    cases w with
    | nil => exact False.elim (hu [] (by simp))
    | cons x xs =>
      have hx : x ∈ v.flatten := he.mem_iff.mp (by simp)
      obtain ⟨ys,t,ht,hr,hs⟩ := beginAt hv hx
      have he' := he.trans ht.symm
      have ht' := he'.nodup hn
      rw [flatten_cons,nodup_append] at hn ht'
      have heq : xs = ys := path (g := g) (a := g x) (b := x)
        (hu (x::xs) (by simp)) (hr (x::ys) (by simp))
        (nodup_cons.mp hn.1).1 (nodup_cons.mp ht'.1).1
      subst ys
      have htail := ih (v := t) (fun w hw => hu w (mem_cons_of_mem _ hw))
        (fun w hw => hr w (mem_cons_of_mem _ hw)) ((perm_append_left_iff _).mp he') hn.2.1
      exact (htail.cons _).trans hs

end Cycles

/-- Two cycle decompositions of one permutation give the same partition. -/
theorem HasType.unique {xs ds es g} (hn : xs.Nodup)
    (hd : HasType xs ds g) (he : HasType xs es g) : ds.Perm es := by
  obtain ⟨u,hu,hd,h₁⟩ := hd
  obtain ⟨v,hv,he,h₂⟩ := he
  exact hd.symm.trans ((Cycles.unique h₁ h₂ (hu.trans hv.symm) (hu.symm.nodup hn)).trans he)

end Thompson
