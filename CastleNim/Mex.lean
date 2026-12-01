import Init

namespace CastleNim

def IsMex {α : Type} (move : α → Prop) (value : α → Nat) (n : Nat) : Prop :=
  (∀ q, move q → value q ≠ n) ∧
  (∀ m, m < n → ∃ q, move q ∧ value q = m)

end CastleNim
