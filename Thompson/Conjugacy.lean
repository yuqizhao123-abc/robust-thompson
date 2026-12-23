import Thompson.Product

/-! A cycle type specifies exactly one conjugacy class on the given finite
ground set. Equality of maps is only required on that set. -/
namespace Thompson
open Factor List

/-- Match cycles, then match their points in cyclic order. -/
theorem conjugacy {xs : Word} {ds : List Nat} {r f : Label}
    (hn : xs.Nodup) (hr : HasType xs ds r) (hf : HasType xs ds f) :
    ∃ σ : Label, (xs.map σ).Perm xs ∧ ∀ x ∈ xs, σ (r x) = f (σ x) := by
  obtain ⟨u,pu,hu,ru⟩ := hr
  obtain ⟨v,pv,hv,fv⟩ := hf
  obtain ⟨σ,_,p,_⟩ := identify u v (pu.symm.nodup hn) (pv.symm.nodup hn)
    (hu.trans hv.symm)
  refine ⟨σ,(pu.symm.map σ).trans ?_,?_⟩
  · rw [map_flatten]
    exact p.flatten.trans pv
  intro x hx
  obtain ⟨w,hw,hx⟩ := mem_flatten.mp (pu.mem_iff.mpr hx)
  have hmem : w.map σ ∈ v := p.mem_iff.mp (mem_map.mpr ⟨w,hw,rfl⟩)
  have eqr := ((loop_iff _ _ _).mp (ru w hw)).2
  have eqf := ((loop_iff _ _ _).mp (fv _ hmem)).2
  rw [map_id] at eqr eqf
  have eq : w.map (σ ∘ r) = w.map (f ∘ σ) := by
    rw [← map_map, ← map_map, eqr, eqf, rot_map]
  exact map_eq_map_iff.mp eq x hx

/-- Relabelling preserves the cycle lengths. -/
theorem HasType.conjugate {xs : Word} {ds : List Nat} {r f σ : Label}
    (hr : HasType xs ds r) (hσ : (xs.map σ).Perm xs)
    (he : ∀ x ∈ xs, σ (r x) = f (σ x)) : HasType xs ds f := by
  obtain ⟨u,pu,hu,ru⟩ := hr
  refine ⟨u.map (map σ),?_,?_,?_⟩
  · rw [←map_flatten]
    exact (pu.map σ).trans hσ
  · rw [sizes_map]
    exact hu
  · exact reads_map σ ru (fun _ _ => rfl) (fun x hx => (he x (pu.mem_iff.mp hx)).symm)

theorem hasType_iff_conjugate {xs : Word} {ds : List Nat} {r f : Label}
    (hn : xs.Nodup) (hr : HasType xs ds r) :
    HasType xs ds f ↔ ∃ σ : Label, (xs.map σ).Perm xs ∧ ∀ x ∈ xs, σ (r x) = f (σ x) :=
  ⟨conjugacy hn hr, fun ⟨_,hσ,he⟩ => hr.conjugate hσ he⟩

private theorem cutWords (xs : Word) (ds : List Nat) (hm : ds.sum = xs.length) :
    ∃ u : Forest, u.flatten = xs ∧ sizes u = ds := by
  induction ds generalizing xs with
  | nil =>
    have h : xs = [] := by simpa using hm.symm
    exact ⟨[],h.symm,rfl⟩
  | cons d ds ih =>
    rw [sum_cons] at hm
    obtain ⟨u,hu,hs⟩ := ih (xs.drop d) (by rw [length_drop]; omega)
    refine ⟨xs.take d :: u,?_,?_⟩
    · rw [flatten_cons,hu,take_append_drop]
    · change (xs.take d).length :: sizes u = d :: ds
      rw [hs,length_take,Nat.min_eq_left (by omega)]

/-- Every partition of the ground-set size occurs as a cycle type. -/
theorem type_exists {xs : Word} {ds : List Nat} (hn : xs.Nodup) (hd : Pos ds)
    (hm : ds.sum = xs.length) : ∃ r : Label, HasType xs ds r := by
  obtain ⟨u,hu,hs⟩ := cutWords xs ds hm
  have pos : ∀ w ∈ u, w ≠ [] := by
    intro w hw
    apply ne_nil_of_length_pos
    exact hd w.length (hs ▸ (show w.length ∈ sizes u from mem_map.mpr ⟨w,hw,rfl⟩))
  obtain ⟨r,hr⟩ := read_exists u (hu.symm ▸ hn) pos
  exact ⟨r,u,.of_eq hu,.of_eq hs,hr⟩

end Thompson
