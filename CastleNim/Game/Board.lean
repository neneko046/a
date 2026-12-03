import CastleNim.Game.Move

namespace CastleNim

def InsideBoard (N : Nat) (p : Nat × Nat) : Prop :=
  p.1 < N ∧ p.2 < N

def IsFiniteMove (k N : Nat) (p q : Nat × Nat) : Prop :=
  InsideBoard N p ∧ IsMove k p q ∧ InsideBoard N q

theorem isFiniteMove_swap_iff (k N : Nat) (p q : Nat × Nat) :
    IsFiniteMove k N p q ↔ IsFiniteMove k N (p.2,p.1) (q.2,q.1) := by
  constructor
  · rintro ⟨⟨hp₁, hp₂⟩, hm, hq₁, hq₂⟩
    exact ⟨⟨hp₂, hp₁⟩, (isMove_swap_iff k p q).mp hm, hq₂, hq₁⟩
  · rintro ⟨⟨hp₂, hp₁⟩, hm, hq₂, hq₁⟩
    exact ⟨⟨hp₁, hp₂⟩, (isMove_swap_iff k p q).mpr hm, hq₁, hq₂⟩

end CastleNim
