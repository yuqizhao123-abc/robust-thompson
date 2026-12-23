import Std

/-! Common vocabulary for the proof of the symmetric group bound. -/
namespace Thompson

structure Counts where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat
  deriving Repr, DecidableEq

instance : Zero Counts := ⟨⟨0,0,0,0,0⟩⟩
instance : Add Counts := ⟨fun a b => ⟨a.one+b.one, a.two+b.two,
    a.three+b.three, a.four+b.four, a.five+b.five⟩⟩

namespace Counts
def mass (a : Counts) : Nat := a.one + 2*a.two + 3*a.three + 4*a.four + 5*a.five
def parts (a : Counts) : List Nat := List.replicate a.one 1 ++ List.replicate a.two 2 ++
  List.replicate a.three 3 ++ List.replicate a.four 4 ++ List.replicate a.five 5
def small (a : Counts) : Prop := a.one = 0 ∧ a.four = 0 ∧ a.five = 0
@[ext] theorem ext {a b : Counts} (h₁ : a.one = b.one) (h₂ : a.two = b.two)
    (h₃ : a.three = b.three) (h₄ : a.four = b.four) (h₅ : a.five = b.five) : a = b := by
  cases a; cases b; simp_all
@[simp] theorem one_add (a b : Counts) : (a+b).one = a.one + b.one := rfl
@[simp] theorem two_add (a b : Counts) : (a+b).two = a.two + b.two := rfl
@[simp] theorem three_add (a b : Counts) : (a+b).three = a.three + b.three := rfl
@[simp] theorem four_add (a b : Counts) : (a+b).four = a.four + b.four := rfl
@[simp] theorem five_add (a b : Counts) : (a+b).five = a.five + b.five := rfl
@[simp] theorem mass_add (a b : Counts) : (a+b).mass = a.mass + b.mass := by
  simp [mass]; omega
@[simp] theorem zero_one : (0 : Counts).one = 0 := rfl
@[simp] theorem zero_two : (0 : Counts).two = 0 := rfl
@[simp] theorem zero_three : (0 : Counts).three = 0 := rfl
@[simp] theorem zero_four : (0 : Counts).four = 0 := rfl
@[simp] theorem zero_five : (0 : Counts).five = 0 := rfl
@[simp] theorem mass_zero : (0 : Counts).mass = 0 := rfl
@[simp] theorem add_zero (a : Counts) : a + 0 = a := by ext <;> simp
@[simp] theorem zero_add (a : Counts) : 0 + a = a := by ext <;> simp
theorem add_assoc (a b c : Counts) : a + b + c = a + (b + c) := by ext <;> simp [Nat.add_assoc]
theorem add_comm (a b : Counts) : a + b = b + a := by ext <;> simp [Nat.add_comm]
end Counts

inductive Pack : Counts → List Nat → Prop
  | nil : Pack 0 []
  | cons {a b : Counts} {d : Nat} {ds : List Nat} (h : a.mass = d)
      (t : Pack b ds) : Pack (a+b) (d :: ds)

def Valid (s : Nat) : Prop := 2 ≤ s ∧ s ≤ 13
def q (s : Nat) : Nat := if s = 2 ∨ s = 5 then 6 else 2
def B (s : Nat) : Nat := s * q s
def weight (ss : List Nat) : Nat := (ss.map B).sum
def ones (ds : List Nat) : Nat := ds.count 1
def Pos (ds : List Nat) : Prop := ∀ d ∈ ds, 0 < d
def EvenType (ds : List Nat) : Prop := ds.sum % 2 = ds.length % 2

def baseline (s : Nat) : Nat := if 6 ≤ s then 2 else 0
def top (s : Nat) : Nat := if s = 2 then 4 else if s = 5 then 8 else 2*(s/3)
def jThrees (s j : Nat) : Nat :=
  if s = 5 then j - 2*(j-6) else if s ≠ 2 ∧ s % 2 = 1 ∧ j = (s+1)/2 then j-2 else j
def p (size j b : Nat) : Counts := ⟨j,(size-j-3*b)/2,b,0,0⟩

inductive Menu (s : Nat) : Counts → Prop
  | singleton (j : Nat) (hj : 1 ≤ j) (hmax : j ≤ (B s + 3)/4) :
      Menu s (p (B s) j (jThrees s j))
  | regular (b : Nat) (hlo : baseline s ≤ b) (hhi : b ≤ top s) (he : b%2=0)
      (hskip : s = 2 → b ≠ 2) : Menu s (p (B s) 0 b)
  | fours (hs : 6 ≤ s) : Menu s ⟨0,s-4,0,2,0⟩
  | five (hs : s = 2) : Menu s ⟨0,2,1,0,1⟩

inductive Select : List Nat → Counts → Prop
  | nil : Select [] 0
  | cons {s ss a b} (h : Menu s a) (t : Select ss b) : Select (s::ss) (a+b)
end Thompson
