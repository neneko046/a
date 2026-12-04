import CastleNim.Game
import CombinatorialGames.Game.Graph
import CombinatorialGames.Game.Impartial.Grundy
import CastleNim.Mex

/-!
# Castle Nim game graphs

The infinite and finite move graphs, their well-foundedness, and the associated impartial games.
-/

namespace CastleNim

def infiniteCastleGraph (k : Nat) : GameGraph (Nat × Nat) where
  moves _ p := {q | IsMove k p q}

instance (k : Nat) : (infiniteCastleGraph k).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : Nat × Nat => p.1 + p.2).wf

noncomputable def infiniteCastleGame (k : Nat) (p : Nat × Nat) : IGame.{0} :=
  (infiniteCastleGraph k).toIGame p

instance (k : Nat) (p : Nat × Nat) : IGame.Impartial (infiniteCastleGame k p) :=
  (infiniteCastleGraph k).impartial_toIGame rfl p

def finiteCastleGraph (k N : Nat) : GameGraph (Fin N × Fin N) where
  moves _ p := {q | IsMove k (p.1.val, p.2.val) (q.1.val, q.2.val)}

instance (k N : Nat) : (finiteCastleGraph k N).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

noncomputable def finiteCastleGame (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteCastleGraph k N).toIGame p

instance (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.Impartial (finiteCastleGame k p) :=
  (finiteCastleGraph k N).impartial_toIGame rfl p

end CastleNim

/-!
# Grundy numbers from mex certificates

Transfer of natural-number mex certificates to the Grundy nimbers of well-founded game graphs.
-/

namespace CastleNim

theorem grundyAux_eq_of_isMex {α : Type} (graph : GameGraph α) [graph.WellFounded]
    (value : α → Nat)
    (hc : ∀ p,
      IsMex (fun q => q ∈ graph.moves Player.right p) value (value p))
    (p : α) :
    (graph.toIGame p : IGame.{0}).grundyAux Player.right = Nimber.of (value p) := by
  induction p using (GameGraph.WellFounded.wf graph).induction with
  | h p ih =>
    obtain ⟨noHit, witness⟩ := hc p
    apply le_antisymm
    · apply IGame.grundyAux_le_of_notMem
      rw [graph.moves_toIGame]
      rintro ⟨_, ⟨q, hq, rfl⟩, heq⟩
      rw [ih q ⟨Player.right, hq⟩] at heq
      apply noHit q hq
      exact Nat.cast_injective (Nimber.of.injective heq)
    · apply IGame.le_grundyAux_iff.mpr
      intro o ho
      have ho' : o < Nimber.of (value p) := ho
      obtain ⟨n, rfl⟩ := Nimber.eq_natCast_of_le_natCast ho'.le
      have hn : n < value p := Nat.cast_lt.mp (Nimber.of.lt_iff_lt.mp ho')
      obtain ⟨q, hq, heq⟩ := witness n hn
      rw [graph.moves_toIGame]
      exact ⟨graph.toIGame q, ⟨q, hq, rfl⟩, by rw [ih q ⟨Player.right, hq⟩, heq]⟩

theorem grundy_infiniteCastleGame_of_isMex (k : Nat)
    (hc : ∀ p, IsMex (IsMove k p) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k p.1 p.2))
    (p : Nat × Nat) :
    IGame.Impartial.grundy (infiniteCastleGame k p) = Nimber.of (infiniteGrundyFormula k p.1 p.2) :=
  grundyAux_eq_of_isMex (infiniteCastleGraph k) (fun q => infiniteGrundyFormula k q.1 q.2) hc p

end CastleNim
