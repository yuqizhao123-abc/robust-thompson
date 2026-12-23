import Thompson.Words
import Thompson.Rules

/-!
# Cutting a target cycle at an unmarked point

An open cycle with label x has two lists of intermediate points. Its copy
in the blue factor uses the external label a in place of x. Before closing,
the first path runs from f(a) to a and the second from x to r(x).
A link comes from two different target cycles. Its paths instead run from
f(a) to r(x), and from x to a. Substitution splices both paths at once.
-/
namespace Thompson
open List

structure Port where
  x : Nat
  l : Word
  u : Word
  deriving Repr
namespace Port
def rest (p : Port) := p.l ++ p.u
def word (p : Port) := p.x :: p.rest
def size (p : Port) := p.word.length
def live (p : Port) (r f : Label) (a : Nat) : Prop :=
  Arc r f (f a) p.l a ∧ Arc r f p.x p.u (r p.x)
def link (p : Port) (r f : Label) (a : Nat) : Prop :=
  Arc r f (f a) p.l (r p.x) ∧ Arc r f p.x p.u a
def insert (p q : Port) : Port := ⟨p.x, q.l ++ q.x :: p.l ++ q.u, p.u⟩
end Port

def body (ps : List Port) (t : Forest) := ps.flatMap Port.rest ++ t.flatten
def labels (ps : List Port) (t : Forest) (z : Label) :=
  ps.map (fun p => z p.x) ++ body ps t

def Fresh (n : Nat) (xs : Word) := xs.Nodup ∧ ∀ x ∈ xs, n ≤ x
def Shape (a : Counts) (ps : List Port) (t : Forest) (z : Label) (s : Pieces) :=
  Marked s ∧ (sizes (red s)).Perm a.parts ∧
  (red s).flatten.Perm (labels ps t id) ∧ (blue s).flatten.Perm (labels ps t z)

def Build (a : Counts) (A D : List Nat) : Prop :=
  ∀ n : Nat, ∃ (ps : List Port) (t : Forest),
    (ps.map Port.size).Perm A ∧ (sizes t).Perm D ∧ Fresh n (labels ps t id) ∧
    ∀ z : Label, ∃ s : Pieces, Shape a ps t z s ∧
      ∀ r f : Label, Reads id r (red s) → Reads id f (blue s) →
        Reads r f t ∧ ∀ p ∈ ps, p.live r f (z p.x)

def Link (a : Counts) (k : Nat) (D : List Nat) : Prop :=
  ∀ n : Nat, ∃ (p : Port) (t : Forest),
    p.size = k ∧ (sizes t).Perm D ∧ Fresh n (labels [p] t id) ∧
    ∀ y : Nat, ∃ s : Pieces, Shape a [p] t (fun _ => y) s ∧
      ∀ r f : Label, Reads id r (red s) → Reads id f (blue s) →
        Reads r f t ∧ p.link r f y

namespace OpenProof
theorem arc_append {r f : Label} {a b c : Nat} {xs ys : Word}
    (h : Arc r f a xs b) (g : Arc r f b ys c) : Arc r f a (xs++ys) c := by
  induction xs generalizing a with
  | nil => simp [Arc] at h; subst a; exact g
  | cons x xs ih =>
    simp only [Arc, cons_append] at *
    exact ⟨h.1,ih h.2⟩

theorem append4 {α : Type} [BEq α] [LawfulBEq α] (a b c d : List α) :
    (a++b++(c++d)).Perm (a++c++(b++d)) := by
  rw [perm_iff_count]; intro i; simp only [count_append]; omega

theorem parts_add (a b : Counts) : (a+b).parts.Perm (a.parts++b.parts) := by
  rw [perm_iff_count]; intro i
  simp only [Counts.parts, Counts.one_add, Counts.two_add, Counts.three_add, Counts.four_add,
    Counts.five_add,count_append,count_replicate]
  split <;> split <;> split <;> split <;> split <;> omega

theorem reads_append {r f : Label} {u v : Forest} :
    Reads r f (u++v) ↔ Reads r f u ∧ Reads r f v := by
  simp only [Reads, mem_append]
  grind

theorem marked_append {s s' : Pieces} (h : Marked s) (h' : Marked s') : Marked (s++s') :=
  fun p hp => (mem_append.mp hp).elim (h p) (h' p)

theorem fresh_union {n : Nat} {X Y : Word} (h : Fresh n X)
    (h' : Fresh (n+X.sum+1) Y) : Fresh n (X++Y) := by
  refine ⟨nodup_append.mpr ⟨h.1,h'.1,?_⟩,?_⟩
  · intro x hx y hy
    have := h'.2 y hy
    have : x ≤ X.sum := by
      obtain ⟨l,r,rfl⟩ := append_of_mem hx
      simp; omega
    omega
  · intro x hx
    rcases mem_append.mp hx with h₁|h₁
    · exact h.2 _ h₁
    · have := h'.2 _ h₁; omega

theorem fresh_perm {n : Nat} {X Y : Word} (h : Fresh n X) (p : X.Perm Y) : Fresh n Y :=
  ⟨h.1.perm p, fun x hx => h.2 x (p.mem_iff.mpr hx)⟩

theorem labels_append (ps qs : List Port) (t u : Forest) (z : Label) :
    (labels ps t z ++ labels qs u z).Perm (labels (ps++qs) (t++u) z) := by
  rw [perm_iff_count]; intro i
  simp [labels,body]; omega

theorem shape_join {a b : Counts} {ps qs ps' : List Port} {t u t' : Forest} {z z' z'' : Label}
    {s w : Pieces} (h : Shape a ps t z s) (k : Shape b qs u z' w)
    (pr : (labels ps t id ++ labels qs u id).Perm (labels ps' t' id))
    (pf : (labels ps t z ++ labels qs u z').Perm (labels ps' t' z'')) :
    Shape (a+b) ps' t' z'' (s++w) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨k₁,k₂,k₃,k₄⟩ := k
  unfold Shape
  simp only [red,blue,sizes,map_append,flatten_append]
  exact ⟨marked_append h₁ k₁, (h₂.append k₂).trans (parts_add a b).symm,
    (h₃.append k₃).trans pr, (h₄.append k₄).trans pf⟩

theorem empty : Build 0 [] [] := by
  intro n
  refine ⟨[],[],.rfl,.rfl,⟨.nil, by simp [labels,body]⟩,fun z => ⟨[],?_,?_⟩⟩
  · exact ⟨by simp [Marked],.rfl,.rfl,.rfl⟩
  · simp [Reads]

theorem disjoint {a b A D C E} (h : Build a A D) (k : Build b C E) :
    Build (a+b) (A++C) (D++E) := by
  intro n
  obtain ⟨ps,t,hp,ht,hf,H⟩ := h n
  obtain ⟨qs,u,kp,kt,kf,K⟩ := k (n+(labels ps t id).sum+1)
  refine ⟨ps++qs,t++u,by rw [map_append]; exact hp.append kp,
    by unfold sizes; rw [map_append]; exact ht.append kt,
    fresh_perm (fresh_union hf kf) (labels_append ..),?_⟩
  intro z
  obtain ⟨s,hs,hh⟩ := H z
  obtain ⟨w,kw,kk⟩ := K z
  refine ⟨s++w,shape_join hs kw (labels_append ..) (labels_append ..),?_⟩
  intro r f hr hf'
  simp only [red,blue,map_append,reads_append] at hr hf'
  obtain ⟨ht',hl⟩ := hh r f hr.1 hf'.1
  obtain ⟨kt',kl⟩ := kk r f hr.2 hf'.2
  exact ⟨reads_append.mpr ⟨ht',kt'⟩,fun p pm => (mem_append.mp pm).elim (hl p) (kl p)⟩

theorem reorder {a A A' D D'} (h : Build a A D) (p : List.Perm A A') (q : List.Perm D D') :
    Build a A' D' := by
  intro n
  obtain ⟨ps,t,hp,ht,g⟩ := h n
  exact ⟨ps,t,hp.trans p,ht.trans q,g⟩

theorem wrap_perm (ps : List Port) (t : Forest) :
    (labels ps t id).Perm ((ps.map Port.word ++ t).flatten) := by
  induction ps with
  | nil => simp [labels,body]
  | cons p ps ih =>
    rw [perm_iff_count] at *
    intro i
    specialize ih i
    simp [labels,body,Port.word,count_cons] at *
    omega

theorem close {a A D} (h : Build a A D) : Build a [] (A++D) := by
  intro n
  obtain ⟨ps,t,hp,ht,hf,H⟩ := h n
  let u := ps.map Port.word ++ t
  have hu : (labels ps t id).Perm u.flatten := wrap_perm ps t
  refine ⟨[],u,.rfl,?_,fresh_perm hf hu,?_⟩
  · simp only [u,sizes,map_append,map_map]; exact hp.append ht
  intro z
  obtain ⟨s,⟨m,v,w,b⟩,g⟩ := H id
  refine ⟨s,⟨m,v,w.trans hu,b.trans hu⟩,?_⟩
  intro r f hr hf'
  obtain ⟨hrf,hl⟩ := g r f hr hf'
  refine ⟨reads_append.mpr ⟨?_,hrf⟩,by simp⟩
  intro l hmem
  obtain ⟨p,hp',rfl⟩ := mem_map.mp hmem
  exact arc_append (hl p hp').1 (hl p hp').2

theorem square {a D} (h : Build a [] D) : Square a.parts D := by
  obtain ⟨ps,t,hp,ht,hf,H⟩ := h 0
  have : ps = [] := by simpa using hp.length_eq
  subst ps
  obtain ⟨s,⟨m,v,w,b⟩,g⟩ := H id
  exact ⟨s,t,hf.1.perm w.symm,b.trans w.symm,w.symm,m,v,ht,fun r f hr hf' => (g r f hr hf').1⟩
end OpenProof
end Thompson
