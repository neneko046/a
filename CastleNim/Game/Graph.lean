import CastleNim.Game.Board
import CombinatorialGames.Game.Graph
import CombinatorialGames.Game.Impartial.Grundy

namespace CastleNim

def castleGraph (k : Nat) : GameGraph (Nat × Nat) where
  moves _ p := {q | IsMove k p q}

instance (k : Nat) : (castleGraph k).WellFounded where
  wf := Subrelation.wf (fun ⟨_, h⟩ => h) (isMove_wellFounded k)

noncomputable def castleGame (k : Nat) (p : Nat × Nat) : IGame.{0} :=
  (castleGraph k).toIGame p

instance (k : Nat) (p : Nat × Nat) : IGame.Impartial (castleGame k p) :=
  (castleGraph k).impartial_toIGame rfl p

def finiteGraph (k N : Nat) : GameGraph (Fin N × Fin N) where
  moves _ p := {q | IsMove k (p.1.val, p.2.val) (q.1.val, q.2.val)}

instance (k N : Nat) : (finiteGraph k N).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => isMove_sum_lt k _ _ h)
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

noncomputable def finiteGame (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteGraph k N).toIGame p

instance (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.Impartial (finiteGame k p) :=
  (finiteGraph k N).impartial_toIGame rfl p

end CastleNim
