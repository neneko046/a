import CombinatorialGames.Game.Graph
import CombinatorialGames.Game.Impartial.Grundy

/-!
# Castle Nim

Grundy numbers for BOJ 25626 on infinite and finite boards, with zero-based coordinates.
-/

namespace CastleNim

/-- Move exactly `k` in Chebyshev distance, strictly decreasing the coordinate sum. -/
def IsMove (k : Nat) (p q : Nat × Nat) : Prop :=
  max (Int.natAbs ((p.1 : Int) - q.1)) (Int.natAbs ((p.2 : Int) - q.2)) = k ∧
    q.1 + q.2 < p.1 + p.2

/-- The natural-number move relation is well founded by coordinate sum. -/
theorem IsMove.sum_lt (k : Nat) (p q : Nat × Nat) (h : IsMove k p q) :
    q.1 + q.2 < p.1 + p.2 := h.2

/-- Both players have exactly the legal Castle Nim moves. -/
def infiniteCastleGraph (k : Nat) : GameGraph (Nat × Nat) where
  moves _ p := {q | IsMove k p q}

instance (k : Nat) : (infiniteCastleGraph k).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : Nat × Nat => p.1 + p.2).wf

/-- The impartial game at a zero-based position on the infinite board. -/
noncomputable def infiniteCastleGame (k : Nat) (p : Nat × Nat) : IGame.{0} :=
  (infiniteCastleGraph k).toIGame p

instance (k : Nat) (p : Nat × Nat) : IGame.Impartial (infiniteCastleGame k p) :=
  (infiniteCastleGraph k).impartial_toIGame rfl p

/-- The move graph on an `N × N` board. The position type enforces both bounds. -/
def finiteCastleGraph (k N : Nat) : GameGraph (Fin N × Fin N) where
  moves _ p := {q | IsMove k (p.1.val, p.2.val) (q.1.val, q.2.val)}

instance (k N : Nat) : (finiteCastleGraph k N).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => IsMove.sum_lt k _ _ h)
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

/-- The impartial game at a zero-based position on a finite board. -/
noncomputable def finiteCastleGame (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteCastleGraph k N).toIGame p

instance (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.Impartial (finiteCastleGame k p) :=
  (finiteCastleGraph k N).impartial_toIGame rfl p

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

namespace Finite

def boundaryStripValue (c r s : Int) : Int := if r ≤ s then 1 else max (3 + c + s) (r + 1)

def boundaryValueInt (k c a b : Int) : Int :=
  if a / k = 2 ∧ b / k = 3 then boundaryStripValue c (a % k) (b % k)
  else if a / k = 3 ∧ b / k = 2 then boundaryStripValue c (b % k) (a % k)
  else infiniteGrundyFormulaInt k a b

def boundaryValue (k c a b : Nat) : Nat := (boundaryValueInt k c a b).toNat

end Finite

def finiteGrundyFormula (k N a b : Nat) : Nat :=
  if 2 ≤ k ∧ N = 3 * k + 1 then Finite.boundaryValue k 0 a b
  else if 4 ≤ k ∧ N = 3 * k + 2 then Finite.boundaryValue k 1 a b
  else infiniteGrundyFormula k a b

/-- The infinite-board Grundy nimber is given by the explicit infinite-board formula. -/
theorem grundy_infiniteCastleGame (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IGame.Impartial.grundy (infiniteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1 p.2) := by
  sorry

/-- The formula is correct at every position outside the two exceptional families. -/
theorem grundy_finiteCastleGame_eq_infiniteGrundyFormula (k N : Nat) (hk : 0 < k)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  sorry

/-- Each exceptional board has a position where the formula gives the wrong Grundy nimber. -/
theorem exists_grundy_finiteCastleGame_ne_infiniteGrundyFormula (k N : Nat)
    (hN : (2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) :
    ∃ p : Fin N × Fin N, IGame.Impartial.grundy (finiteCastleGame k p) ≠
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  sorry

/-- Closed Grundy formula for every finite board, including exceptional sizes. -/
theorem grundy_finiteCastleGame (k N : Nat) (hk : 0 < k)
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (finiteGrundyFormula k N p.1.val p.2.val) := by
  sorry

/-- The positions where truncating the board changes the infinite-board formula.
    The coordinates are sorted so both orientations are included. -/
def IsBoundaryDiscrepancy (k N a b : Nat) : Prop :=
  ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) ∧
  min a b / k = 2 ∧ max a b / k = 3 ∧
  max a b % k < min a b % k ∧ min a b % k ≤ max a b % k + 3


/-- Exact positions where the finite and infinite games have different Grundy nimbers. -/
theorem grundy_finiteCastleGame_ne_grundy_infiniteCastleGame_iff
    (k N : Nat) (hk : 0 < k) (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) ≠
      IGame.Impartial.grundy (infiniteCastleGame k (p.1.val, p.2.val)) ↔
        IsBoundaryDiscrepancy k N p.1.val p.2.val := by
  sorry

end CastleNim
