import CastleNim.Formula.Value

namespace CastleNim
namespace Finite

def boundaryStripValue (c r s : Int) : Int := if r≤s then 1 else max (3+c+s) (r+1)

def boundaryValueInt (k c a b : Int) : Int :=
  if a/k=2 ∧ b/k=3 then boundaryStripValue c (a%k) (b%k)
  else if a/k=3 ∧ b/k=2 then boundaryStripValue c (b%k) (a%k)
  else infiniteGrundyFormulaInt k a b

theorem boundaryValueInt_comm (k c a b : Int) :
    boundaryValueInt k c a b = boundaryValueInt k c b a := by
  unfold boundaryValueInt
  by_cases h : a/k=2 ∧ b/k=3
  · simp [h, h.1, h.2]
  · by_cases h' : a/k=3 ∧ b/k=2
    · simp [h', h'.1, h'.2]
    · have h1 : ¬(b/k=2 ∧ a/k=3) := by omega
      have h2 : ¬(b/k=3 ∧ a/k=2) := by omega
      simp [h,h',h1,h2,infiniteGrundyFormulaInt_comm]

def boundaryValue (k c a b : Nat) : Nat := (boundaryValueInt k c a b).toNat

end Finite

-- Public closed formula for every finite board.
def finiteGrundyFormula (k N a b : Nat) : Nat :=
  if 2≤k ∧ N=3*k+1 then Finite.boundaryValue k 0 a b
  else if 4≤k ∧ N=3*k+2 then Finite.boundaryValue k 1 a b
  else infiniteGrundyFormula k a b

/-- The finite formula is invariant under swapping the two coordinates. -/
theorem finiteGrundyFormula_comm (k N a b : Nat) :
    finiteGrundyFormula k N a b = finiteGrundyFormula k N b a := by
  unfold finiteGrundyFormula
  split
  · unfold Finite.boundaryValue; rw [Finite.boundaryValueInt_comm]
  · split
    · unfold Finite.boundaryValue; rw [Finite.boundaryValueInt_comm]
    · exact infiniteGrundyFormula_comm k a b

end CastleNim
