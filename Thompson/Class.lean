import Thompson.Main

/-! A version expressed as equality of predicates, with the class defined
directly by conjugation. Maps that agree on xs represent the same permutation. -/
namespace Thompson
open List

def classOf (xs : Word) (r f : Label) : Prop :=
  ∃ σ : Label, (xs.map σ).Perm xs ∧ ∀ i ∈ xs, σ (r i) = f (σ i)

def squareOf (xs : Word) (C : Label → Prop) (g : Label) : Prop :=
  ∃ x y : Label, C x ∧ C y ∧ ∀ i ∈ xs, x (y i) = g i

/-- A representative of any given partition exists, and its conjugacy class is
exactly the predicate specifying the cycle type. -/
theorem classOfType {xs : Word} {ds : List Nat} (hn : xs.Nodup) (hd : Pos ds)
    (hm : ds.sum = xs.length) :
    ∃ r, HasType xs ds r ∧ classOf xs r = HasType xs ds := by
  obtain ⟨r,hr⟩ := type_exists hn hd hm
  exact ⟨r,hr,funext fun _ => propext (hasType_iff_conjugate hn hr).symm⟩

/-- For any representative r of the indicated cycle type, its class squares to Aₙ. -/
theorem conjugacyClassSquare (n : Nat) (hn : 0 < n) (ds : List Nat)
    (hd : Pos ds) (hm : ds.sum = n) (h : ds.length ≤ n/4 - 100)
    (r : Label) (hr : HasType (range n) ds r) :
    squareOf (range n) (classOf (range n) r) = Alternating (range n) := by
  have eq : classOf (range n) r = HasType (range n) ds :=
    funext fun _ => propext (hasType_iff_conjugate nodup_range hr).symm
  rw [eq]
  exact funext fun g => propext (theorem1 n hn ds hd hm h g)

end Thompson
