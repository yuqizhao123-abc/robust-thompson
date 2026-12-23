import Thompson.Product

/-!
# Cycle decomposition for an arbitrary permutation on a finite set

Remove the first element of the enumeration, bypass it in the successor
map, and reinsert it immediately before its successor after induction.
-/
namespace Thompson
open Factor List
namespace Cycles

theorem loop_eq {g : Label} {w : Word} :
    Loop id g w ↔ w ≠ [] ∧ w.map g = rot w := by
  simp [loop_iff]

theorem move (g : Label) (x : Nat) (a b : Word) (h : Loop id g (a ++ x :: b)) :
    Loop id g (x :: (b ++ a)) := by
  induction a generalizing b with
  | nil => simpa using h
  | cons y a ih =>
    have he := (loop_eq.mp h).2
    have h' : Loop id g (rot ((y::a) ++ x :: b)) := by
      apply loop_eq.mpr
      refine ⟨by simp [rot],?_⟩
      rw [←rot_map,he]
    have h'' : Loop id g (a ++ x :: (b ++ [y])) := by simpa [rot] using h'
    simpa using ih (b ++ [y]) h''

theorem beginAt {t : Forest} {g : Label} {y : Nat} (h : Reads id g t)
    (hy : y ∈ t.flatten) :
    ∃ (w : Word) (u : Forest), ((y::w)::u).flatten.Perm t.flatten ∧
      Reads id g ((y::w)::u) ∧ (sizes ((y::w)::u)).Perm (sizes t) := by
  obtain ⟨v,hv,hy⟩ := mem_flatten.mp hy
  obtain ⟨a,b,rfl⟩ := append_of_mem hy
  obtain ⟨l,r,rfl⟩ := append_of_mem hv
  have hw : (y::(b++a)).Perm (a++y::b) :=
    (List.perm_append_comm.cons y).trans List.perm_middle.symm
  have hm : (l ++ (a ++ y::b) :: r).Perm ((a ++ y::b)::(l++r)) := perm_middle
  refine ⟨b++a,l++r,(hw.append (.refl _)).trans hm.flatten.symm,?_,?_⟩
  · intro v hv
    rcases mem_cons.mp hv with rfl|hv
    · exact move g y a b (h _ (by simp))
    · exact h v (by simp at hv ⊢; grind)
  · unfold sizes
    rw [map_cons,hw.length_eq]
    exact hm.symm.map length

def substituteLabel (x y : Nat) : Label := fun i => if i = x then y else i

theorem untouched {xs : Word} {x : Nat} (y : Nat) (hx : x ∉ xs) :
    xs.map (substituteLabel x y) = xs := by
  have h : xs.map (substituteLabel x y) = xs.map id := by
    apply map_eq_map_iff.mpr
    intro i hi
    simp [substituteLabel,show i ≠ x by rintro rfl; exact hx hi]
  exact h.trans (map_id _)

theorem restore {x : Nat} {g : Label} {ys : Word}
    (hy : g x ∉ ys.map g) :
    (ys.map (substituteLabel x (g x) ∘ g)).map (substituteLabel (g x) x) = ys.map g := by
  rw [map_map]
  apply map_eq_map_iff.mpr
  intro i hi
  have h : g i ≠ g x := fun eq => hy (mem_map.mpr ⟨i,hi,eq⟩)
  by_cases e : g i = x
  · simp [substituteLabel,e]
  · simp [substituteLabel,e,h]

theorem insert {x : Nat} {g : Label} {w : Word} {u : Forest}
    (hn : ((g x::w)::u).flatten.Nodup)
    (hy : g x ∉ ((g x::w)::u).flatten.map g)
    (h : Reads id (substituteLabel x (g x) ∘ g) ((g x::w)::u)) :
    Reads id g ((x::g x::w)::u) := by
  have hout : g x ∉ w ++ u.flatten := (nodup_cons.mp hn).1
  have hw : g x ∉ w := fun h => hout (mem_append.mpr (.inl h))
  intro v hv
  apply loop_eq.mpr
  rcases mem_cons.mp hv with rfl|hv
  · have hm : g x ∉ (g x::w).map g :=
      fun h => hy (by rw [flatten_cons,map_append]; exact mem_append.mpr (.inl h))
    have hr := (loop_eq.mp (h (g x::w) (by simp))).2
    refine ⟨by simp,?_⟩
    rw [map_cons,←restore hm,hr]
    simp [rot,untouched x hw,substituteLabel]
  · have hm : g x ∉ v.map g := by
      intro hmem
      obtain ⟨i,hi,he⟩ := mem_map.mp hmem
      exact hy (mem_map.mpr ⟨i,mem_flatten.mpr ⟨v,mem_cons_of_mem _ hv,hi⟩,he⟩)
    have hv' : g x ∉ v :=
      fun h => hout (mem_append.mpr (.inr (mem_flatten.mpr ⟨v,hv,h⟩)))
    obtain ⟨hne',hr⟩ := loop_eq.mp (h v (mem_cons_of_mem _ hv))
    refine ⟨hne',?_⟩
    rw [←restore hm,hr]
    exact untouched _ fun e => hv' ((rot_perm v).mem_iff.mp e)

end Cycles
open Cycles

/-- Every permutation on the enumerated set has a disjoint cycle forest.
Fixed points occur as words of length one. -/
theorem cycles (xs : Word) (g : Label) (hn : xs.Nodup) (hp : (xs.map g).Perm xs) :
    ∃ t : Forest, t.flatten.Perm xs ∧ Reads id g t := by
  induction xs generalizing g with
  | nil => exact ⟨[],.nil,by simp [Reads]⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := nodup_cons.mp hn
    rw [map_cons] at hp
    by_cases e : g x = x
    · rw [e] at hp
      obtain ⟨t,ht,hg⟩ := ih g hxs hp.cons_inv
      refine ⟨[x]::t,ht.cons x,?_⟩
      intro w hw
      rcases mem_cons.mp hw with rfl|hw
      · exact e
      · exact hg _ hw
    · have hy : g x ∈ xs := (mem_cons.mp (hp.mem_iff.mp mem_cons_self)).resolve_left e
      have hyy : g x ∉ xs.map g := (nodup_cons.mp (hp.symm.nodup hn)).1
      have h' := hp.map (substituteLabel x (g x))
      rw [map_cons,map_cons,untouched (g x) hx,map_map] at h'
      have ha : substituteLabel x (g x) (g x) = g x := by simp [substituteLabel,e]
      have hb : substituteLabel x (g x) x = g x := by simp [substituteLabel]
      rw [ha,hb] at h'
      obtain ⟨t,ht,hg⟩ := ih _ hxs h'.cons_inv
      obtain ⟨w,u,hu,hg',_⟩ := beginAt hg (ht.mem_iff.mpr hy)
      have hu' := hu.trans ht
      exact ⟨(x::g x::w)::u,hu'.cons x,insert (hu'.symm.nodup hxs)
        (fun h => hyy ((hu'.map g).mem_iff.mp h)) hg'⟩

end Thompson
