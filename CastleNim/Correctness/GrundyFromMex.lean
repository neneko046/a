import CastleNim.Game.Graph
import CastleNim.Mex.Position

namespace CastleNim

theorem grundyAux_eq_of_mex {α : Type} (graph : GameGraph α) [graph.WellFounded]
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

theorem grundy_eq_candidate_of_mex (k : Nat)
    (hc : ∀ p, IsMex (IsMove k p) (fun q => candidateValue k q.1 q.2)
      (candidateValue k p.1 p.2))
    (p : Nat × Nat) :
    IGame.Impartial.grundy (castleGame k p) = Nimber.of (candidateValue k p.1 p.2) :=
  grundyAux_eq_of_mex (castleGraph k) (fun q => candidateValue k q.1 q.2) hc p

end CastleNim
