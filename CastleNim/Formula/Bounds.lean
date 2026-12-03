import CastleNim.Formula.Finite
import CastleNim.Arithmetic

namespace CastleNim.Formula

theorem quotientParity_bounded (u v : Int) :
    0 ≤ quotientParity u v ∧ quotientParity u v ≤ 3 := by
  unfold quotientParity
  omega

theorem quotientOneValue_ge_two
    (k v r s : Int) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) :
    2 ≤ quotientOneValue k v r s := by
  unfold quotientOneValue
  repeat' split <;> omega

theorem quotientOneValue_nonneg
    (k v r s : Int) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) :
    0 ≤ quotientOneValue k v r s := by
  have h := quotientOneValue_ge_two k v r s hk hr0 hs0
  omega

theorem stripOffset_nonneg (k q r s : Int) (hk : 0 < k) :
    0 ≤ stripOffset k q r s := by
  have hz0 : 0 ≤ (q-s-3) % (k+2) := Int.emod_nonneg _ (by omega)
  have hz1 : (q-s-3) % (k+2) < k+2 := Int.emod_lt_of_pos _ (by omega)
  rw [stripOffset_eq_normalized]
  unfold normalizeStrip stripOffsetFromNormalized stripPositiveOffset positiveStripOffset ridgeOffset stripBaseOffset earlyRidgeOffset
  dsimp only
  generalize (q-s-3) % (k+2) = z at hz0 hz1 ⊢
  generalize hp : (if z < r-s+1 then z else z-(r-s+1)) = p
  generalize hg : (if z < r-s+1 then k+2-(r-s+1) else r-s+1) = g
  have bounds : 0 ≤ p ∧ 1 ≤ k+2-p-g := by
    by_cases h : z < r-s+1 <;> simp only [h, ite_true, ite_false] at hp hg <;> omega
  clear hp hg
  generalize k+2-p-g = n at bounds ⊢
  generalize hb : (if n ≤ 5 then n-5+max g 5 else n-5) = base
  have hbase : 0 ≤ base := by
    split at hb <;> omega
  repeat' split <;> omega

theorem infiniteGrundyFormulaInt_nonneg (k a b : Int) (hk : 0 < k) :
    0 ≤ infiniteGrundyFormulaInt k a b := by
  unfold infiniteGrundyFormulaInt orderedBlockValue
  dsimp only
  have hr := remainder_bounds k (min a b) hk
  have hs := remainder_bounds k (max a b) hk
  by_cases hu : (min a b / k) = 1
  · rw [ite_eq_left hu]
    exact quotientOneValue_nonneg k _ _ _ hk hr.1 hs.1
  · rw [ite_eq_right hu]
    by_cases hAdj : (max a b / k) = (min a b / k) + 1 ∧
        (min a b % k) > (max a b % k)
    · rw [ite_eq_left hAdj]
      unfold adjacentStripValue
      split
      · omega
      · have h := stripOffset_nonneg k ((min a b / k))
          ((min a b % k)) ((max a b % k)) hk
        omega
    · rw [ite_eq_right hAdj]
      exact (quotientParity_bounded _ _).1

end CastleNim.Formula

namespace CastleNim.Finite

theorem boundaryValueInt_nonneg (k c a b : Int) (hk : 0<k) (hc : 0≤c) :
    0≤boundaryValueInt k c a b := by
  unfold boundaryValueInt
  have ha := remainder_bounds k a hk
  have hb := remainder_bounds k b hk
  split
  · unfold boundaryStripValue; simp only [Int.max_def]; repeat' first | omega | split
  · split
    · unfold boundaryStripValue; simp only [Int.max_def]; repeat' first | omega | split
    · exact Formula.infiniteGrundyFormulaInt_nonneg k a b hk

end CastleNim.Finite
