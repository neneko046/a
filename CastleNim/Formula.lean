import CastleNim.Arithmetic

namespace CastleNim

def stripBaseOffset (g n : Int) : Int :=
  if n ≤ 5 then n - 5 + max g 5 else n - 5

def ridgeOffset (pos n base : Int) : Int :=
  max base (pos + n + n % 2 + (if pos ≤ 4 ∧ n ≤ 2 then 2 else 0))

def earlyRidgeOffset (k q p : Int) : Int :=
  if q ≤ 5 then max (q + 2) (k - 4 + q % 2)
  else k - 4 + (if p = 5 then 2 else 0)

def positiveStripOffset (pos gap n : Int) (useBase : Prop) [Decidable useBase]
    (ridge : Int → Int) : Int :=
  let base := stripBaseOffset gap n
  if useBase then base
  else if pos = 1 then n
  else if n ≤ 4 ∧ min pos (gap - 4) = 2 then ridge base
  else base

def stripOffsetFromNormalized (k pos gap : Int) (special : Prop) [Decidable special]
    (positive : Int) : Int :=
  if k ≤ 3 then
    if pos = 0 then 1
    else if k = 3 ∧ pos = 1 ∧ gap = 2 then 2 else 0
  else if special then 3
  else if pos = 0 then 0
  else if k = 4 ∧ gap = 2 ∧ pos ≤ 2 then pos + 1
  else positive

def normalizeStrip (k raw h : Int) (F : Int → Int → Int → Int) : Int :=
  let L := k+2
  let z := raw % L
  let p := if z < h then z else z-h
  let g := if z < h then L-h else h
  F p g (L-p-g)


def stripPositiveOffset (k q raw pos gap n : Int) : Int :=
  positiveStripOffset pos gap n (n > 5 ∨ (raw < 0 ∧ q ≤ 3)) fun base =>
    if gap = 6 ∧ raw < 0 ∧ q + n ≤ 7 then earlyRidgeOffset k q pos
    else ridgeOffset pos n base

-- A single label in normalized coordinates, for all valid widths and layers.
def normalizedLayerOffset (k q p g n : Int) : Int :=
  stripOffsetFromNormalized k p g (k=4 ∧ q=2 ∧ p=1 ∧ g=3)
    (stripPositiveOffset k q (q-2-p) p g n)

def stripOffset (k q r s : Int) : Int :=
  let L := k + 2
  let raw := q - s - 3
  let h := r - s + 1
  let z := raw % L
  let pos := if z < h then z else z - h
  let gap := if z < h then L - h else h
  let n := L - pos - gap
  let base := stripBaseOffset gap n
  if k ≤ 3 then
    if pos = 0 then 1
    else if k = 3 ∧ pos = 1 ∧ gap = 2 then 2 else 0
  else if k = 4 ∧ q = 2 ∧ r = 3 ∧ s = 1 then 3
  else if pos = 0 then 0
  else if k = 4 ∧ gap = 2 ∧ pos ≤ 2 then pos + 1
  else if n > 5 ∨ (raw < 0 ∧ q ≤ 3) then base
  else if pos = 1 then n
  else if n ≤ 4 ∧ min pos (gap - 4) = 2 then
    if gap = 6 ∧ raw < 0 ∧ q + n ≤ 7 then
      earlyRidgeOffset k q pos
    else
      ridgeOffset pos n base
  else base

theorem stripOffset_eq_normalized (k q r s : Int) :
    stripOffset k q r s =
      normalizeStrip k (q-s-3) (r-s+1) fun p g n =>
        stripOffsetFromNormalized k p g (k = 4 ∧ q = 2 ∧ r = 3 ∧ s = 1)
          (stripPositiveOffset k q (q-s-3) p g n) := rfl

-- The raw-coordinate test is determined by the left endpoint whenever active.
theorem stripOffset_eq_normalizedLayer (k q r s : Int) (hq : 2≤q)
    (hs : 0≤s) (hrs : s<r) (hrk : r<k) :
    stripOffset k q r s = normalizeStrip k (q-s-3) (r-s+1) (normalizedLayerOffset k q) := by
  let L := k+2
  let raw := q-s-3
  let h := r-s+1
  let z := raw%L
  let p := if z<h then z else z-h
  let g := if z<h then L-h else h
  let n := L-p-g
  have hz0 : 0≤z := Int.emod_nonneg _ (by dsimp [L]; omega)
  have hz1 : z<L := Int.emod_lt_of_pos _ (by dsimp [L]; omega)
  have hn : 1≤n := by dsimp [n,p,g]; split <;> omega
  have hw (hq6 : q≤6) : raw<0 ↔ q-1≤p := by
    have hz : z = if raw<0 then raw+L else raw := emod_centered L raw (by dsimp [L,raw]; omega) (by dsimp [L,raw]; omega)
    by_cases hneg : raw<0
    · rw [ite_eq_left hneg] at hz
      have hzh : ¬ z<h := by dsimp [raw,L,h] at hz; omega
      simp only [p,ite_eq_right hzh]
      dsimp [raw,L,h] at *; omega
    · rw [ite_eq_right hneg] at hz
      dsimp [p]; split <;> dsimp [raw,L,h] at * <;> omega
  have he : (k=4 ∧ q=2 ∧ r=3 ∧ s=1) ↔ (k=4 ∧ q=2 ∧ p=1 ∧ g=3) := by
    by_cases H : k=4 ∧ q=2
    · obtain ⟨hk4,hq2⟩ := H
      have hz : z = raw+L := emod_negative _ _ (by dsimp [L,raw]; omega) (by dsimp [raw]; omega)
      have hzh : ¬ z<h := by dsimp [h,L,raw] at *; omega
      simp only [p,g,ite_eq_right hzh,hk4,hq2,true_and]
      dsimp [h,L,raw] at *; omega
    · omega
  change stripOffsetFromNormalized k p g (k=4 ∧ q=2 ∧ r=3 ∧ s=1)
    (stripPositiveOffset k q raw p g n) = normalizedLayerOffset k q p g n
  unfold normalizedLayerOffset stripPositiveOffset
  by_cases hq6 : q≤6
  · simp only [he, hw hq6, show q-2-p<0 ↔ q-1≤p by omega]
  · simp only [he, show ¬(raw<0 ∧ q≤3) by omega, show ¬(q-2-p<0 ∧ q≤3) by omega,
      show ¬(g=6 ∧ raw<0 ∧ q+n≤7) by omega, show ¬(g=6 ∧ q-2-p<0 ∧ q+n≤7) by omega, or_false, ite_false]

def quotientOneValue (k v r s : Int) : Int :=
  if v = 1 then max r s + 2
  else if v = 2 then
    if r = 0 ∧ s = 0 then k + 2
    else if s ≤ 1 ∧ r > s then k + 3 - s
    else if r > s then s + 1 else 2
  else if v = 3 ∧ s = 2 ∧ k ≥ 4 then 4
  else 2 * (1 % 2) + (if s = 0 then (1 + v) % 2 else 1 - (1 + v) % 2)

def quotientParity (u v : Int) : Int :=
  2 * (u % 2) + ((u + v) % 2)

def adjacentStripValue (k u r s : Int) : Int :=
  if u = 0 then s + 2 else 4 + stripOffset k u r s

def orderedBlockValue (k u v r s : Int) : Int :=
  if u = 1 then quotientOneValue k v r s
  else if v = u + 1 ∧ r > s then adjacentStripValue k u r s
  else quotientParity u v

def infiniteGrundyFormulaInt (k a b : Int) : Int :=
  let x := min a b
  let y := max a b
  orderedBlockValue k (x / k) (y / k) (x % k) (y % k)

def infiniteGrundyFormula (k a b : Nat) : Nat :=
  (infiniteGrundyFormulaInt k a b).toNat

theorem infiniteGrundyFormula_eq_toNat (k a b : Nat) :
    infiniteGrundyFormula k a b = (infiniteGrundyFormulaInt k a b).toNat := rfl

theorem infiniteGrundyFormulaInt_comm (k a b : Int) :
    infiniteGrundyFormulaInt k a b = infiniteGrundyFormulaInt k b a := by
  simp only [infiniteGrundyFormulaInt, Int.min_comm, Int.max_comm]

theorem infiniteGrundyFormula_comm (k a b : Nat) :
    infiniteGrundyFormula k a b = infiniteGrundyFormula k b a := by
  simp only [infiniteGrundyFormula_eq_toNat, infiniteGrundyFormulaInt_comm]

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
  · simp [h]
  · by_cases h' : a/k=3 ∧ b/k=2
    · simp [h']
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
