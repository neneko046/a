import CastleNim.Correctness.Grundy
import CastleNim.Correctness.FiniteGrundy
import CastleNim.Finite.Comparison

/-!
# Pointwise comparison of finite and infinite games

The exact boundary positions where the two games have different Grundy nimbers.
-/

namespace CastleNim

/-- Exact positions where the finite and infinite games have different Grundy nimbers. -/
theorem grundy_finiteCastleGame_ne_grundy_infiniteCastleGame_iff
    (k N : Nat) (hk : 0 < k) (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) ≠
      IGame.Impartial.grundy (infiniteCastleGame k (p.1.val, p.2.val)) ↔
        IsBoundaryDiscrepancy k N p.1.val p.2.val := by
  rw [grundy_finiteCastleGame k N hk p,
    grundy_infiniteCastleGame k hk (p.1.val, p.2.val),
    ← finiteGrundyFormula_ne_infiniteGrundyFormula_iff k N p.1.val p.2.val hk
      p.1.isLt p.2.isLt]
  constructor
  · intro h he
    apply h
    rw [he]
  · intro h he
    exact h (Nat.cast_injective (Nimber.of.injective he))

end CastleNim
