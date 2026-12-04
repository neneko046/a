import CastleNim.Infinite
import CastleNim.Boundary.Mex
import CastleNim.Boundary.Small

namespace CastleNim
theorem isMex_finiteGrundyFormula (k N : Nat) (hk : 0<k) (p : Nat × Nat) (hp : InsideBoard N p) :
    IsMex (IsFiniteMove k N p) (fun q => finiteGrundyFormula k N q.1 q.2)
      (finiteGrundyFormula k N p.1 p.2) := by
  by_cases h1 : 2≤k ∧ N=3*k+1
  · simp only [finiteGrundyFormula, ite_eq_left h1]
    simpa only [h1.2,Nat.add_zero] using Finite.isMex_boundaryValue k 0 h1.1 (by omega) (by omega) p (by simpa only [h1.2,Nat.add_zero] using hp)
  · by_cases h2 : 4≤k ∧ N=3*k+2
    · simp only [finiteGrundyFormula, ite_eq_right h1, ite_eq_left h2]
      simpa only [h2.2,show 3*k+1+1=3*k+2 by omega] using Finite.isMex_boundaryValue k 1 (by omega) (by omega) (by omega) p (by simpa only [h2.2,show 3*k+1+1=3*k+2 by omega] using hp)
    · simp only [finiteGrundyFormula, ite_eq_right h1, ite_eq_right h2]
      by_cases h : N≤3*k ∨ 3*k+3≤N
      · exact finite_mex_of_witness_cap k N p hp h (mexAtWitnessCap_infiniteGrundyFormula k hk p)
      · exact finite_boundary_mex_of_small k N (by omega) p hp

end CastleNim

/-!
# Finite-board Grundy numbers

Transfer of the complete finite-board mex theorem to impartial games.
-/

namespace CastleNim

/-- Closed Grundy formula for every finite board, including the two exceptional sizes. -/
theorem grundy_finiteCastleGame (k N : Nat) (hk : 0 < k)
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (finiteGrundyFormula k N p.1.val p.2.val) := by
  apply grundyAux_eq_of_isMex (finiteCastleGraph k N)
    (fun q => finiteGrundyFormula k N q.1.val q.2.val)
  intro x
  let coords := (x.1.val, x.2.val)
  have hx : InsideBoard N coords := ⟨x.1.isLt, x.2.isLt⟩
  obtain ⟨noHit, witness⟩ := isMex_finiteGrundyFormula k N hk coords hx
  constructor
  · intro q hq
    exact noHit (q.1.val, q.2.val) ⟨hx, hq, q.1.isLt, q.2.isLt⟩
  · intro n hn
    obtain ⟨q, ⟨_, hmove, hq₁, hq₂⟩, hvalue⟩ := witness n hn
    exact ⟨(⟨q.1, hq₁⟩, ⟨q.2, hq₂⟩), hmove, hvalue⟩

end CastleNim

namespace CastleNim
theorem grundy_finiteCastleGame_eq_infiniteGrundyFormula (k N : Nat) (hk : 0 < k)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  have h1 : ¬ (2 ≤ k ∧ N = 3 * k + 1) := fun h => hN (Or.inl h)
  have h2 : ¬ (4 ≤ k ∧ N = 3 * k + 2) := fun h => hN (Or.inr h)
  rw [grundy_finiteCastleGame k N hk p]
  simp only [finiteGrundyFormula, ite_eq_right h1, ite_eq_right h2]

end CastleNim
