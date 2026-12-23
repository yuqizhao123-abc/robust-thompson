import Thompson.Words

/-! The inclusion in the alternating group.

The sign of a permutation on a finite set is represented here by the
difference, modulo two, between the inversion counts of an enumeration
and its image. We prove that the choice of enumeration does not matter,
and compute the sign of a permutation read from cyclic words.
-/

namespace Thompson
namespace Sign
open List

def inv : Word → Nat
  | [] => 0
  | x::xs => xs.countP (fun y => decide (y < x)) + inv xs

private theorem inv_swap {x y : Nat} (h : x ≠ y) (xs : Word) :
    (inv (x::y::xs) + 1) % 2 = inv (y::x::xs) % 2 := by
  simp only [inv, countP_cons, decide_eq_true_eq]
  split <;> split <;> omega

private theorem prefix_inv {u v : Word} (p : u.Perm v) (w : Word) :
    inv (w++u) + inv v = inv (w++v) + inv u := by
  induction w with
  | nil => simp [Nat.add_comm]
  | cons x w ih =>
    have e := (p.append_left w).countP_eq (fun y => decide (y < x))
    simp only [cons_append, inv, e]
    omega

private theorem reindex {u v : Word} {r : Label} (p : u.Perm v) (h : u.Nodup)
    (hr : (u.map r).Nodup) :
    (inv u + inv (v.map r)) % 2 = (inv v + inv (u.map r)) % 2 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [nodup_cons] at h
    rw [map_cons, nodup_cons] at hr
    have t := ih h.2 hr.2
    have e := p.countP_eq (fun y => decide (y < x))
    have f := (p.map r).countP_eq (fun y => decide (y < r x))
    simp only [map_cons, inv, e, f]
    omega
  | swap x y xs =>
    simp only [map_cons] at hr ⊢
    have a := inv_swap (x := y) (y := x) (by
      intro e; exact (nodup_cons.mp h).1 (mem_cons.mpr (.inl e))) xs
    have b := inv_swap (x := r y) (y := r x) (by
      intro e; exact (nodup_cons.mp hr).1 (mem_cons.mpr (.inl e))) (xs.map r)
    omega
  | trans p _ ih ik =>
    have a := ih h hr
    have b := ik (p.nodup h) ((p.map r).nodup hr)
    omega

private theorem moveHead {x : Nat} {xs : Word} (hx : x ∉ xs) (ys : Word) :
    (inv (x :: (xs ++ ys)) + xs.length) % 2 = inv (xs ++ x::ys) % 2 := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [mem_cons, not_or] at hx
    have s := inv_swap hx.1 (xs ++ ys)
    have a := ih hx.2
    have p : (x :: (xs ++ ys)).Perm (xs ++ x::ys) := perm_middle.symm
    have b := prefix_inv p [z]
    simp only [nil_append, cons_append, length_cons] at b ⊢
    omega

private theorem arc_map {r : Label} {x y : Nat} {w : Word} (h : Arc id r x w y) :
    x :: w.map r = w ++ [y] := by
  induction w generalizing x with
  | nil => simp [Arc] at h; simp [h]
  | cons z w ih =>
    simp only [Arc,id_eq] at h
    simp [h.1, ih h.2]

private theorem read_perm {r : Label} {u : Forest} (h : Reads id r u) :
    (u.flatten.map r).Perm u.flatten := by
  induction u with
  | nil => exact .rfl
  | cons w u ih =>
    have hw := h w (by simp)
    have tail := ih (fun t ht => h t (mem_cons_of_mem _ ht))
    rw [flatten_cons, map_append]
    apply Perm.append _ tail
    cases w with
    | nil => exact .rfl
    | cons x xs =>
      rw [map_cons, arc_map hw]
      exact perm_append_singleton _ _

private theorem read_parity {r : Label} {u : Forest} (h : Reads id r u)
    (hn : u.flatten.Nodup) :
    (inv u.flatten + u.flatten.length) % 2 =
      (inv (u.flatten.map r) + u.length) % 2 := by
  induction u with
  | nil => rfl
  | cons w u ih =>
    have hw := h w (by simp)
    have hu : Reads id r u := fun t ht => h t (mem_cons_of_mem _ ht)
    rw [flatten_cons, nodup_append] at hn
    have tail := ih hu hn.2.1
    cases w with
    | nil => exact False.elim hw
    | cons x xs =>
      have e := moveHead (nodup_cons.mp hn.1).1 u.flatten
      have f := prefix_inv (read_perm hu) (xs++[x])
      rw [flatten_cons,length_append,length_cons,length_cons,map_append,map_cons,arc_map hw]
      simp only [append_assoc, nil_append, id_eq, cons_append] at f ⊢
      omega

theorem in_order {r : Label} {u : Forest} {w : Word} (h : Reads id r u)
    (p : u.flatten.Perm w) (hn : w.Nodup) :
    (inv w + w.length) % 2 = (inv (w.map r) + u.length) % 2 := by
  have n := p.symm.nodup hn
  have a := read_parity h n
  have b := reindex p n ((read_perm h).symm.nodup n)
  have e := p.length_eq
  omega

private theorem same_sign {r f : Label} {u v : Forest} {w : Word}
    (hr : Reads id r u) (hf : Reads id f v) (hn : w.Nodup)
    (hu : u.flatten.Perm w) (hv : v.flatten.Perm w) (hs : (sizes u).Perm (sizes v)) :
    inv (w.map r) % 2 = inv (w.map f) % 2 := by
  have a := in_order hr hu hn
  have b := in_order hf hv hn
  have e := hs.length_eq
  simp only [sizes, length_map] at e
  omega

end Sign
open Sign

/-- Two factors with the same cycle type have even quotient. -/
theorem parity {r f g : Label} {u v t : Forest} (hr : Reads id r u)
    (hf : Reads id f v) (hg : Reads id g t) (hn : t.flatten.Nodup)
    (hu : u.flatten.Perm t.flatten) (hv : v.flatten.Perm t.flatten)
    (hs : (sizes u).Perm (sizes v)) (he : ∀ x ∈ t.flatten, f x = r (g x)) :
    EvenType (sizes t) := by
  have a := same_sign hr hf hn hu hv hs
  have b := read_parity hg hn
  have e : (t.flatten.map g).map r = t.flatten.map f := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => (he x hx).symm
  have fperm : (t.flatten.map f).Perm t.flatten :=
    ((hv.symm.map f).trans (read_perm hf)).trans hv
  have n : ((t.flatten.map g).map r).Nodup := e.symm ▸ fperm.symm.nodup hn
  have c := reindex (read_perm hg) ((read_perm hg).symm.nodup hn) n
  rw [e] at c
  unfold EvenType sizes
  rw [←List.length_flatten, List.length_map]
  omega

end Thompson
