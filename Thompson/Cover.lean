import Thompson.Conjugacy
import Thompson.Cycles
import Thompson.Parity

/-!
# The class square on a finite set

On a duplicate-free enumeration xs, (xs.map g).Perm xs says that g is a
permutation. The identity and the image enumeration have the same inversion
parity precisely when g is even. ClassSquare uses literal composition.
-/
namespace Thompson
open List

def ClassSquare (xs : Word) (ds : List Nat) (g : Label) : Prop :=
  ∃ x y : Label, HasType xs ds x ∧ HasType xs ds y ∧ ∀ i ∈ xs, x (y i) = g i

def Alternating (xs : Word) (g : Label) : Prop :=
  (xs.map g).Perm xs ∧ Sign.inv (xs.map g) % 2 = Sign.inv xs % 2

theorem transport {xs ys : Word} {ds : List Nat} {g : Label} (p : xs.Perm ys)
    (h : ClassSquare xs ds g) : ClassSquare ys ds g := by
  obtain ⟨x,y,⟨u,hu,hs,hr⟩,⟨v,hv,ht,hf⟩,he⟩ := h
  exact ⟨x,y,⟨u,hu.trans p,hs,hr⟩,⟨v,hv.trans p,ht,hf⟩,fun i hi => he i (p.mem_iff.mpr hi)⟩

theorem image {xs : Word} {ds : List Nat} {g : Label} (h : ClassSquare xs ds g) :
    (xs.map g).Perm xs := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  have eq : xs.map g = (xs.map y).map x := by
    rw [map_map]; exact map_congr_left (fun i hi => (he i hi).symm)
  rw [eq]; exact (hy.perm.map x).trans hx.perm

theorem parity_iff {xs : Word} {g : Label} {t : Forest} (hn : xs.Nodup)
    (p : t.flatten.Perm xs) (h : Reads id g t) :
    Alternating xs g ↔ EvenType (sizes t) := by
  have hs := Sign.in_order h p hn
  have hp := (p.symm.map g).trans (h.perm.trans p)
  have hl := p.length_eq
  unfold EvenType sizes Alternating
  rw [←length_flatten,length_map]
  exact ⟨fun he => by have := he.2; omega, fun he => ⟨hp,by omega⟩⟩

theorem product_even {xs : Word} {ds : List Nat} {g : Label} (hn : xs.Nodup)
    (h : ClassSquare xs ds g) : Alternating xs g := by
  obtain ⟨t,ht,hg⟩ := cycles xs g hn (image h)
  have nt := ht.symm.nodup hn
  obtain ⟨_,_,⟨_,hu,hs,hr⟩,⟨_,hv,hs',hf⟩,he⟩ :=
    (product_iff t ds nt g hg).mp (transport ht.symm h)
  exact (parity_iff hn ht hg).mpr (parity hr hf hg nt hu hv (hs.trans hs'.symm) he)

theorem cover_of_square {xs : Word} {ds : List Nat} (hn : xs.Nodup)
    (allTypes : ∀ μ, Pos μ → EvenType μ → μ.sum = xs.length → Square ds μ)
    (g : Label) (hg : Alternating xs g) : ClassSquare xs ds g := by
  obtain ⟨t,ht,hr⟩ := cycles xs g hn hg.1
  have ht' : Pos (sizes t) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hi
    exact List.length_pos_iff.mpr ((Factor.loop_iff _ _ _).mp (hr w hw)).1
  have sq := allTypes (sizes t) ht' ((parity_iff hn ht hr).mp hg)
    (by unfold sizes; rw [← length_flatten]; exact ht.length_eq)
  have nt := ht.symm.nodup hn
  obtain ⟨r,f,u,v,hu,hv,pu,pv,hu',hv',he⟩ := factor sq t .rfl nt g hr
  apply transport ht
  exact (product_iff t ds nt g hr).mpr ⟨r,f,⟨u,hu,pu,hu'⟩,⟨v,hv,pv,hv'⟩,he⟩

end Thompson
