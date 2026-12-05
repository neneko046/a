import CastleNim.Arithmetic

namespace CastleNim

def stripBaseOffset (g n : Int) : Int :=
  if n ≤ 5 then n - 5 + max g 5 else n - 5

def transientRidgeOffset (k q p : Int) : Int :=
  if q ≤ 5 then max (q + 2) (k - 4 + q % 2)
  else k - 4 + (if p = 5 then 2 else 0)

namespace Strip.Stationary

-- p: left endpoint, h: gap, n: right margin.
def bandOffset (p h n : Int) : Int :=
  if p = 0 then 0
  else if 5 < n then n - 5
  else if p = 1 ∨ h ≤ 5 then n
  else if h = 6 ∧ n ≤ 4 then
    p + n + n % 2 + (if p ≤ 4 ∧ n ≤ 2 then 2 else 0)
  else if p = 2 ∧ n ≤ 4 then max (n + h - 5) 6
  else n + h - 5

def onRepresentatives (k : Int) (f : Int → Int → Int) (x y : Int) : Int :=
  f (min (x % (k + 2)) (y % (k + 2))) (max (x % (k + 2)) (y % (k + 2)))

end Strip.Stationary

namespace Strip.Chord

-- p: left endpoint, h: gap, n: right margin; k = p+h+n-2.
def layerBandOffset (k q p h n : Int) : Int :=
  if q ≤ 3 ∧ q - 1 ≤ p then stripBaseOffset h n
  else if 4 ≤ q ∧ q - 1 ≤ p ∧ h = 6 ∧ q + n ≤ 7 then transientRidgeOffset k q p
  else Stationary.bandOffset p h n

def bandOffset (q p h n : Int) : Int := layerBandOffset (p + h + n - 2) q p h n

-- Ordered chord view of the single band value definition.
def orderedChordOffset (k q a b : Int) : Int := layerBandOffset k q a (b - a) (k + 2 - b)

end Strip.Chord

namespace Strip

/-- Small widths have a separate finite chart, including one opening exception. -/
def smallLayerOffset (k q a b : Int) : Int :=
  if k ≤ 3 then
    if a = 0 then 1 else if k = 3 ∧ a = 1 ∧ b - a = 2 then 2 else 0
  else if k = 4 ∧ q = 2 ∧ a = 1 ∧ b = 4 then 3
  else if a = 0 then 0
  else if b - a = 2 ∧ a ≤ 2 then a + 1
  else k + 2 - b

/-- The layer label on the circle of length `k+2`. -/
def layerOffset (k q : Int) : Int → Int → Int :=
  Stationary.onRepresentatives k fun a b =>
    if k ≤ 4 then smallLayerOffset k q a b else Chord.orderedChordOffset k q a b

end Strip

/-- Strip offset: sort the two circular endpoints and read the layer chart. -/
def stripOffset (k q r s : Int) : Int :=
  Strip.layerOffset k q (q - s - 3) (q - r - 4)

def quotientOneValue (k v r s : Int) : Int :=
  if v = 1 then max r s + 2
  else if v = 2 then
    if r = 0 ∧ s = 0 then k + 2
    else if s ≤ 1 ∧ r > s then k + 3 - s
    else if r > s then s + 1 else 2
  else if v = 3 ∧ s = 2 ∧ k ≥ 4 then 4
  else 2 + (v + (if s = 0 then 1 else 0)) % 2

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

def boundaryStripValue (c r s : Int) : Int := if r ≤ s then 1 else max (3 + c + s) (r + 1)

def boundaryValueInt (k c a b : Int) : Int :=
  if a / k = 2 ∧ b / k = 3 then boundaryStripValue c (a % k) (b % k)
  else if a / k = 3 ∧ b / k = 2 then boundaryStripValue c (b % k) (a % k)
  else infiniteGrundyFormulaInt k a b

theorem boundaryValueInt_comm (k c a b : Int) :
    boundaryValueInt k c a b = boundaryValueInt k c b a := by
  unfold boundaryValueInt
  by_cases h : a / k = 2 ∧ b / k = 3
  · simp [h]
  · by_cases h' : a / k = 3 ∧ b / k = 2
    · simp [h']
    · have h1 : ¬(b / k = 2 ∧ a / k = 3) := by omega
      have h2 : ¬(b / k = 3 ∧ a / k = 2) := by omega
      simp [h, h', h1, h2, infiniteGrundyFormulaInt_comm]

def boundaryValue (k c a b : Nat) : Nat := (boundaryValueInt k c a b).toNat

end Finite

-- Public closed formula for every finite board.
def finiteGrundyFormula (k N a b : Nat) : Nat :=
  if 2 ≤ k ∧ N = 3 * k + 1 then Finite.boundaryValue k 0 a b
  else if 4 ≤ k ∧ N = 3 * k + 2 then Finite.boundaryValue k 1 a b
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
  unfold stripOffset Strip.layerOffset Strip.Stationary.onRepresentatives
  dsimp only
  have hx := remainder_bounds (k + 2) (q - s - 3) (by omega)
  have hy := remainder_bounds (k + 2) (q - r - 4) (by omega)
  generalize ha : min ((q - s - 3) % (k + 2)) ((q - r - 4) % (k + 2)) = a
  generalize hb : max ((q - s - 3) % (k + 2)) ((q - r - 4) % (k + 2)) = b
  have ha0 : 0 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hn : 1 ≤ k + 2 - b := by omega
  split
  · unfold Strip.smallLayerOffset
    repeat' first | omega | split
  · unfold Strip.Chord.orderedChordOffset Strip.Chord.layerBandOffset
      Strip.Stationary.bandOffset stripBaseOffset transientRidgeOffset
    repeat' first | omega | split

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

theorem boundaryValueInt_nonneg (k c a b : Int) (hk : 0 < k) (hc : 0 ≤ c) :
    0 ≤ boundaryValueInt k c a b := by
  unfold boundaryValueInt
  have ha := remainder_bounds k a hk
  have hb := remainder_bounds k b hk
  split
  · unfold boundaryStripValue; simp only [Int.max_def]; repeat' first | omega | split
  · split
    · unfold boundaryStripValue; simp only [Int.max_def]; repeat' first | omega | split
    · exact Formula.infiniteGrundyFormulaInt_nonneg k a b hk

end CastleNim.Finite
