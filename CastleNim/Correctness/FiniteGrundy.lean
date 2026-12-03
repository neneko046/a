import CastleNim.Correctness.GrundyFromMex
import CastleNim.Finite.Mex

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
