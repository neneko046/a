import CastleNim.Formula.Finite
import CastleNim.Formula.Bounds
import CastleNim.Game.Board
import CastleNim.AdjacentStrip.QuotientTwo.Value

namespace CastleNim

/-- The positions where truncating the board changes the infinite-board formula.
    The coordinates are sorted so both orientations are included. -/
def IsBoundaryDiscrepancy (k N a b : Nat) : Prop :=
  ((2 ≤ k ∧ N = 3*k+1) ∨ (4 ≤ k ∧ N = 3*k+2)) ∧
  min a b / k = 2 ∧ max a b / k = 3 ∧
  max a b % k < min a b % k ∧ min a b % k ≤ max a b % k + 3

namespace Finite
open Block

private theorem boundaryStripValue_ne_blockValue_iff (k c r s : Int)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s ≤ c) :
    boundaryStripValue c r s ≠ blockValue k 2 3 r s ↔ s < r ∧ r ≤ s+3 := by
  rw [AdjacentStrip.QuotientTwo.block_value k r s hk hr (by omega)]
  unfold boundaryStripValue AdjacentStrip.QuotientTwo.smallKValue AdjacentStrip.QuotientTwo.value
  simp only [Int.max_def]
  repeat' first | omega | split

private theorem boundaryValueInt_ne_infiniteGrundyFormulaInt_iff (k c a b : Int)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (hab : a ≤ b) (hb : b ≤ 3*k+c) :
    boundaryValueInt k c a b ≠ infiniteGrundyFormulaInt k a b ↔
      a/k=2 ∧ b/k=3 ∧ b%k<a%k ∧ a%k≤b%k+3 := by
  let u := a/k; let v := b/k; let r := a%k; let s := b%k
  have hr := remainder_bounds k a (by omega)
  have hs := remainder_bounds k b (by omega)
  have ea : u*k+r=a := by simpa [u,r,Int.mul_comm] using quotient_remainder_eq k a
  have eb : v*k+s=b := by simpa [v,s,Int.mul_comm] using quotient_remainder_eq k b
  have ho : LexLE u r v s := (blockCoord_le_iff_lexLE k u v r s (by omega) hr hs).1 (by omega)
  have huv : u≤v := by unfold LexLE at ho; omega
  have hc' : LexLE v s 3 c := (blockCoord_le_iff_lexLE k v 3 s c (by omega) hs (by omega)).1 (by omega)
  unfold boundaryValueInt
  by_cases h : a/k=2 ∧ b/k=3
  · have h' : v=3 := h.2
    have h'' : u=2 := h.1
    have hsc : s≤c := by unfold LexLE at hc'; omega
    rw [ite_eq_left h]
    have hval := infiniteGrundyFormulaInt_eq_blockValue k u v r s (by omega) hr hs
    rw [ea,eb,h'',h'] at hval
    change boundaryStripValue c r s ≠ infiniteGrundyFormulaInt k a b ↔ _
    rw [hval]
    simp only [h.1,h.2,true_and]
    exact boundaryStripValue_ne_blockValue_iff k c r s hk hc hcase hr ⟨hs.1,hsc⟩
  · rw [ite_eq_right h]
    have hn : ¬(a/k=3 ∧ b/k=2) := by change ¬(u=3 ∧ v=2); omega
    rw [ite_eq_right hn]
    constructor
    · intro he; exact False.elim (he rfl)
    · intro he; exact False.elim (h ⟨he.1,he.2.1⟩)

private theorem boundaryValue_ne_infiniteGrundyFormula_iff (k c a b : Nat)
    (hk : 2 ≤ k) (hc : c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (hab : a ≤ b) (hb : b < 3*k+1+c) :
    boundaryValue k c a b ≠ infiniteGrundyFormula k a b ↔
      a/k=2 ∧ b/k=3 ∧ b%k<a%k ∧ a%k≤b%k+3 := by
  have h := boundaryValueInt_ne_infiniteGrundyFormulaInt_iff k c a b (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnonneg := boundaryValueInt_nonneg k c a b (by omega) (by omega)
  have hn := Formula.infiniteGrundyFormulaInt_nonneg k a b (by omega)
  rw [infiniteGrundyFormula_eq_toNat]
  unfold boundaryValue
  have hcast : (boundaryValueInt k c a b).toNat ≠ (infiniteGrundyFormulaInt k a b).toNat ↔
      boundaryValueInt k c a b ≠ infiniteGrundyFormulaInt k a b := by omega
  rw [hcast,h]
  omega

end Finite

/-- Exact pointwise comparison of the two explicit formulas, on the finite board. -/
theorem finiteGrundyFormula_ne_infiniteGrundyFormula_iff (k N a b : Nat)
    (hk : 0 < k) (ha : a < N) (hb : b < N) :
    finiteGrundyFormula k N a b ≠ infiniteGrundyFormula k a b ↔ IsBoundaryDiscrepancy k N a b := by
  have ordered (x y : Nat) (hxy : x ≤ y) (hy : y < N) :
      finiteGrundyFormula k N x y ≠ infiniteGrundyFormula k x y ↔ IsBoundaryDiscrepancy k N x y := by
    unfold finiteGrundyFormula IsBoundaryDiscrepancy
    rw [Nat.min_eq_left hxy,Nat.max_eq_right hxy]
    by_cases h1 : 2≤k ∧ N=3*k+1
    · rw [ite_eq_left h1]
      simp only [h1,true_or,true_and]
      exact Finite.boundaryValue_ne_infiniteGrundyFormula_iff k 0 x y h1.1 (by omega) (by omega) hxy (by omega)
    · by_cases h2 : 4≤k ∧ N=3*k+2
      · rw [ite_eq_right h1,ite_eq_left h2]
        simp only [h2,or_true,true_and]
        exact Finite.boundaryValue_ne_infiniteGrundyFormula_iff k 1 x y (by omega) (by omega) (by omega) hxy (by omega)
      · simp [h1,h2]
  by_cases hab : a≤b
  · exact ordered a b hab hb
  · rw [finiteGrundyFormula_comm k N a b, infiniteGrundyFormula_comm k a b]
    simpa only [IsBoundaryDiscrepancy,Nat.min_comm,Nat.max_comm] using ordered b a (by omega) ha

end CastleNim
