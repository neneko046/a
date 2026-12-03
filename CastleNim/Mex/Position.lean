import CastleNim.Mex
import CastleNim.Game.Move
import CastleNim.Formula.Value

namespace CastleNim

def witnessCap (k : Nat) (p : Nat × Nat) : Nat :=
  let height := max p.1 p.2
  if height < 3 * k then height else max height (3 * k + 2)

theorem height_le_witnessCap (k : Nat) (p : Nat × Nat) :
    max p.1 p.2 ≤ witnessCap k p := by
  change max p.1 p.2 ≤
    (if max p.1 p.2 < 3*k then max p.1 p.2
     else max (max p.1 p.2) (3*k+2))
  by_cases hh : max p.1 p.2 < 3*k
  · simp [hh]
  · simpa only [hh, ite_false] using
      Nat.le_max_left (max p.1 p.2) (3*k+2)

def MexWithHeightBound (k : Nat) (p : Nat × Nat) (cap : Nat) : Prop :=
  (∀ q, IsMove k p q → infiniteGrundyFormula k q.1 q.2 ≠ infiniteGrundyFormula k p.1 p.2) ∧
  (∀ m, m < infiniteGrundyFormula k p.1 p.2 →
    ∃ q, IsMove k p q ∧ infiniteGrundyFormula k q.1 q.2 = m ∧ max q.1 q.2 ≤ cap)

def MexAtWitnessCap (k : Nat) (p : Nat × Nat) : Prop :=
  CastleNim.MexWithHeightBound k p (witnessCap k p)

theorem MexWithHeightBound.toIsMex (k : Nat) (p : Nat × Nat) (cap : Nat)
    (h : MexWithHeightBound k p cap) :
    IsMex (IsMove k p) (fun q => infiniteGrundyFormula k q.1 q.2) (infiniteGrundyFormula k p.1 p.2) := by
  constructor
  · exact h.1
  · intro m hm
    obtain ⟨q, hmove, hvalue, _⟩ := h.2 m hm
    exact ⟨q, hmove, hvalue⟩

end CastleNim

namespace CastleNim

theorem mexAtWitnessCap_swap (k x y : Nat)
    (h : MexAtWitnessCap k (x,y)) :
    MexAtWitnessCap k (y,x) := by
  have hcap : witnessCap k (y,x) = witnessCap k (x,y) := by
    simp [witnessCap, Nat.max_comm]
  constructor
  · intro q hmove
    have hm := (isMove_swap_iff k (y,x) q).mp hmove
    simpa only [infiniteGrundyFormula_comm] using h.1 (q.2,q.1) hm
  · intro m hm
    rw [infiniteGrundyFormula_comm k y x] at hm
    obtain ⟨q,hq,hv,hh⟩ := h.2 m hm
    refine ⟨(q.2,q.1), (isMove_swap_iff k (x,y) q).mp hq, ?_, ?_⟩
    · simpa only [infiniteGrundyFormula_comm] using hv
    · simpa only [hcap, Nat.max_comm] using hh

end CastleNim
