import CastleNim.Correctness.GrundyFromMex
import CastleNim.Correctness.Mex
import CastleNim.Correctness.FiniteGrundy
import CastleNim.Finite.Comparison

/-!
# Infinite-board correctness and finite-board agreement

The infinite-board Grundy formula and the original finite-board agreement and discrepancy results.
-/

namespace CastleNim

theorem grundy_infiniteCastleGame (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IGame.Impartial.grundy (infiniteCastleGame k p) = Nimber.of (infiniteGrundyFormula k p.1 p.2) :=
  grundy_infiniteCastleGame_of_isMex k (isMex_infiniteGrundyFormula k hk) p

theorem grundy_finiteCastleGame_eq_infiniteGrundyFormula (k N : Nat) (hk : 0 < k)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  have h1 : ¬ (2 ≤ k ∧ N = 3 * k + 1) := fun h => hN (Or.inl h)
  have h2 : ¬ (4 ≤ k ∧ N = 3 * k + 2) := fun h => hN (Or.inr h)
  rw [grundy_finiteCastleGame k N hk p]
  simp only [finiteGrundyFormula, ite_eq_right h1, ite_eq_right h2]

theorem exists_grundy_finiteCastleGame_ne_infiniteGrundyFormula (k N : Nat)
    (hN : (2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) :
    ∃ p : Fin N × Fin N, IGame.Impartial.grundy (finiteCastleGame k p) ≠
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  have hk : 0 < k := by omega
  have hk1 : 1 < k := by omega
  let p : Fin N × Fin N := (⟨2 * k + 1, by omega⟩, ⟨3 * k, by omega⟩)
  have hd : IsBoundaryDiscrepancy k N p.1.val p.2.val := by
    change IsBoundaryDiscrepancy k N (2 * k + 1) (3 * k)
    unfold IsBoundaryDiscrepancy
    rw [Nat.min_eq_left (show 2 * k + 1 ≤ 3 * k by omega),
      Nat.max_eq_right (show 2 * k + 1 ≤ 3 * k by omega)]
    refine ⟨hN, ?_⟩
    rw [Nat.add_comm (2 * k) 1, Nat.add_mul_div_right _ _ hk,
      Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk1, Nat.mod_eq_of_lt hk1]
    simp [Nat.mul_div_left _ hk]
  refine ⟨p, ?_⟩
  rw [grundy_finiteCastleGame k N hk p]
  intro he
  exact (finiteGrundyFormula_ne_infiniteGrundyFormula_iff k N p.1.val p.2.val
    p.1.isLt p.2.isLt).2 hd (Nat.cast_injective (Nimber.of.injective he))

end CastleNim
