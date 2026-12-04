import Init

namespace CastleNim

def IntPosition.IsMove (k a b a' b' : Int) : Prop :=
  (∃ d : Int, -k ≤ d ∧ d < k ∧ a' = a-k ∧ b' = b+d ∧ 0 ≤ a' ∧ 0 ≤ b') ∨
  (∃ d : Int, -k ≤ d ∧ d < k ∧ a' = a+d ∧ b' = b-k ∧ 0 ≤ a' ∧ 0 ≤ b')

def IsMove (k : Nat) (p q : Nat × Nat) : Prop :=
  max (Int.natAbs ((p.1 : Int) - q.1)) (Int.natAbs ((p.2 : Int) - q.2)) = k ∧
    q.1 + q.2 < p.1 + p.2

/-- Directional characterization of a legal move. -/
theorem isMove_iff (k : Nat) (p q : Nat × Nat) : IsMove k p q ↔
  (q.1 + k = p.1 ∧ p.2 ≤ q.2 + k ∧ q.2 < p.2 + k) ∨
  (q.2 + k = p.2 ∧ p.1 ≤ q.1 + k ∧ q.1 < p.1 + k) := by
  unfold IsMove
  omega

theorem isMove_iff_intPositionIsMove (k : Nat) (p q : Nat × Nat) :
    IsMove k p q ↔ IntPosition.IsMove k p.1 p.2 q.1 q.2 := by
  rw [isMove_iff]
  unfold IntPosition.IsMove
  constructor
  · rintro (⟨hfixed, hlo, hhi⟩ | ⟨hfixed, hlo, hhi⟩)
    · exact Or.inl ⟨(q.2 : Int) - p.2, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
    · exact Or.inr ⟨(q.1 : Int) - p.1, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
  · rintro (⟨d, hlo, hhi, hleft, hright, _, _⟩ | ⟨d, hlo, hhi, hleft, hright, _, _⟩)
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩

theorem isMove_swap_iff (k : Nat) (p q : Nat × Nat) :
    IsMove k p q ↔ IsMove k (p.2,p.1) (q.2,q.1) := by
  simp only [isMove_iff]
  exact or_comm

theorem IntPosition.IsMove.target_nonneg (k a b a' b' : Int) (hm : IntPosition.IsMove k a b a' b') :
    0 ≤ a' ∧ 0 ≤ b' := by
  rcases hm with ⟨_,_,_,_,_,ha,hb⟩ | ⟨_,_,_,_,_,ha,hb⟩ <;> exact ⟨ha,hb⟩

theorem IsMove.sum_lt (k : Nat) (p q : Nat × Nat) (h : IsMove k p q) :
    q.1 + q.2 < p.1 + p.2 := h.2

end CastleNim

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
