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

theorem wellFounded_isMove_flip (k : Nat) :
    WellFounded (fun q p : Nat × Nat => IsMove k p q) := by
  have go : ∀ n : Nat, ∀ p : Nat × Nat, p.1 + p.2 = n →
      Acc (fun q p => IsMove k p q) p := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ p : Nat × Nat,
      p.1 + p.2 = n → Acc (fun q p => IsMove k p q) p) n ?_
    intro n ih p hp
    apply Acc.intro
    intro q hq
    have hsmaller : q.1 + q.2 < n := by
      have hs := IsMove.sum_lt k p q hq
      omega
    exact ih (q.1 + q.2) hsmaller q rfl
  exact ⟨fun p => go (p.1 + p.2) p rfl⟩

end CastleNim
