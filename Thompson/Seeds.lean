import Thompson.Open

/-! Elementary proof combinators used by the generated witnesses. -/
namespace Thompson.Seeds
open List

theorem fresh (n : Nat) (w : Word) (h : w.Nodup) : Fresh n (w.map (n+·)) := by
  constructor
  · apply pairwise_map.mpr
    exact h.imp (by intro a b h e; exact h (Nat.add_left_cancel e))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    omega

theorem push {p : Word × Word} {s : Pieces} (h : Good p) (k : Marked s) :
    Marked (p::s) := by
  intro v hv
  rcases mem_cons.mp hv with rfl|g
  · exact h
  · exact k _ g

theorem rcons {r f : Label} {p : Word} {s : Forest} :
    Reads r f (p::s) ↔ Loop r f p ∧ Reads r f s := by
  simp [Reads]

theorem rnil {r f : Label} : Reads r f [] := by simp [Reads]

theorem liveCons {r f z : Label} {p : Port} {s : List Port}
    (h : p.live r f (z p.x)) (k : ∀ v ∈ s, Port.live v r f (z v.x)) :
    ∀ v ∈ p::s, Port.live v r f (z v.x) := by
  intro v hv
  rcases mem_cons.mp hv with rfl|g
  · exact h
  · exact k _ g
end Thompson.Seeds
