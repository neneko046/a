import CastleNim.Formula.Strip

namespace CastleNim

def stripPositiveOffset (k q raw pos gap n : Int) : Int :=
  positiveStripOffset pos gap n (n > 5 ∨ (raw < 0 ∧ q ≤ 3)) fun base =>
    if gap = 6 ∧ raw < 0 ∧ q + n ≤ 7 then earlyRidgeOffset k q pos
    else ridgeOffset pos n base

def candidateStrip (k q r s : Int) : Int :=
  normalizeStrip k (q-s-3) (r-s+1) fun p g n =>
    stripOffsetFromNormalized k p g (k = 4 ∧ q = 2 ∧ r = 3 ∧ s = 1)
      (stripPositiveOffset k q (q-s-3) p g n)

theorem candidateStrip_eq_normalized (k q r s : Int) :
    candidateStrip k q r s =
      normalizeStrip k (q-s-3) (r-s+1) fun p g n =>
        stripOffsetFromNormalized k p g (k = 4 ∧ q = 2 ∧ r = 3 ∧ s = 1)
          (stripPositiveOffset k q (q-s-3) p g n) := rfl

def candidateQuotientOne (k v r s : Int) : Int :=
  if v = 1 then max r s + 2
  else if v = 2 then
    if r = 0 ∧ s = 0 then k + 2
    else if s ≤ 1 ∧ r > s then k + 3 - s
    else if r > s then s + 1 else 2
  else if v = 3 ∧ s = 2 ∧ k ≥ 4 then 4
  else 2 * (1 % 2) + (if s = 0 then (1 + v) % 2 else 1 - (1 + v) % 2)

def quotientParity (u v : Int) : Int :=
  2 * (u % 2) + ((u + v) % 2)

def adjacentValue (k u r s : Int) : Int :=
  if u = 0 then s + 2 else 4 + candidateStrip k u r s

def orderedBlockValue (k u v r s : Int) : Int :=
  if u = 1 then candidateQuotientOne k v r s
  else if v = u + 1 ∧ r > s then adjacentValue k u r s
  else quotientParity u v

def candidateValueInt (k a b : Int) : Int :=
  let x := min a b
  let y := max a b
  orderedBlockValue k (x / k) (y / k) (x % k) (y % k)

def candidateValue (k a b : Nat) : Nat :=
  (candidateValueInt k a b).toNat

theorem candidateValue_eq_toNat (k a b : Nat) :
    candidateValue k a b = (candidateValueInt k a b).toNat := rfl

theorem candidateValueInt_comm (k a b : Int) :
    candidateValueInt k a b = candidateValueInt k b a := by
  simp only [candidateValueInt, Int.min_comm, Int.max_comm]

theorem candidateValue_comm (k a b : Nat) :
    candidateValue k a b = candidateValue k b a := by
  simp only [candidateValue_eq_toNat, candidateValueInt_comm]

end CastleNim
