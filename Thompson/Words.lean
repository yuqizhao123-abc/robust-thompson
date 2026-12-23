import Thompson.Basic
namespace Thompson

abbrev Word := List Nat
abbrev Forest := List Word
abbrev Label := Nat → Nat
abbrev Pieces := List (Word × Word)
def red (s : Pieces) : Forest := s.map Prod.fst
def blue (s : Pieces) : Forest := s.map Prod.snd
def sizes (t : Forest) := t.map List.length
def Good (p : Word × Word) : Prop :=
  0 < p.1.length ∧ p.1.length = p.2.length ∧ (p.1.length = 1 ∨ p.1.head? = p.2.head?)
def Marked (s : Pieces) := ∀ p ∈ s, Good p

/-- Consecutive equations a = r(x₁), f(x₁) = r(x₂), ..., f(xₙ) = b. -/
def Arc (r f : Label) (a : Nat) : Word → Nat → Prop
  | [], b => a = b
  | x::xs, b => a = r x ∧ Arc r f (f x) xs b

def Loop (r f : Label) : Word → Prop
  | [] => False
  | x::xs => Arc r f (f x) xs (r x)
def Reads (r f : Label) (t : Forest) := ∀ w ∈ t, Loop r f w
def Follows (s : Pieces) (t : Forest) :=
  ∀ r f : Label, Reads id r (red s) → Reads id f (blue s) → Reads r f t

def Square (ds μ : List Nat) : Prop :=
  ∃ (s : Pieces) (t : Forest), (red s).flatten.Nodup ∧
    (blue s).flatten.Perm (red s).flatten ∧ t.flatten.Perm (red s).flatten ∧
    Marked s ∧ (sizes (red s)).Perm ds ∧ (sizes t).Perm μ ∧ Follows s t

end Thompson
