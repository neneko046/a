import CastleNim.Formula.Strip

namespace CastleNim

def stripPositiveOffset (k q raw pos gap n : Int) : Int :=
  positiveStripOffset pos gap n (n > 5 ∨ (raw < 0 ∧ q ≤ 3)) fun base =>
    if gap = 6 ∧ raw < 0 ∧ q + n ≤ 7 then earlyRidgeOffset k q pos
    else ridgeOffset pos n base

def stripOffset (k q r s : Int) : Int :=
  let L := k + 2
  let raw := q - s - 3
  let h := r - s + 1
  let z := raw % L
  let pos := if z < h then z else z - h
  let gap := if z < h then L - h else h
  let n := L - pos - gap
  let base := if n ≤ 5 then n - 5 + max gap 5 else n - 5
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
      if q ≤ 5 then max (q + 2) (k - 4 + q % 2)
      else k - 4 + (if pos = 5 then 2 else 0)
    else
      max base (pos + n + n % 2 + (if pos ≤ 4 ∧ n ≤ 2 then 2 else 0))
  else base

theorem stripOffset_eq_normalized (k q r s : Int) :
    stripOffset k q r s =
      normalizeStrip k (q-s-3) (r-s+1) fun p g n =>
        stripOffsetFromNormalized k p g (k = 4 ∧ q = 2 ∧ r = 3 ∧ s = 1)
          (stripPositiveOffset k q (q-s-3) p g n) := rfl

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
  let step : Int := k
  let small := min (a : Int) (b : Int)
  let large := max (a : Int) (b : Int)
  let u := small / step
  let v := large / step
  let r := small % step
  let s := large % step
  let value :=
    if u = 1 then quotientOneValue step v r s
    else if v = u + 1 ∧ r > s then
      if u = 0 then s + 2 else 4 + stripOffset step u r s
    else 2 * (u % 2) + ((u + v) % 2)
  value.toNat

theorem infiniteGrundyFormula_eq_toNat (k a b : Nat) :
    infiniteGrundyFormula k a b = (infiniteGrundyFormulaInt k a b).toNat := rfl

theorem infiniteGrundyFormulaInt_comm (k a b : Int) :
    infiniteGrundyFormulaInt k a b = infiniteGrundyFormulaInt k b a := by
  simp only [infiniteGrundyFormulaInt, Int.min_comm, Int.max_comm]

theorem infiniteGrundyFormula_comm (k a b : Nat) :
    infiniteGrundyFormula k a b = infiniteGrundyFormula k b a := by
  simp only [infiniteGrundyFormula_eq_toNat, infiniteGrundyFormulaInt_comm]

end CastleNim
