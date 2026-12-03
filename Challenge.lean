import CombinatorialGames.Game.Graph
import CombinatorialGames.Game.Impartial.Grundy

/-! Castle Nim on infinite and finite boards, with zero-based coordinates. Standalone extended comparator. -/

namespace CastleNim

/-- A move on zero-based natural-number coordinates. -/
def IsMove (k : Nat) (p q : Nat × Nat) : Prop :=
  (q.1 + k = p.1 ∧ p.2 ≤ q.2 + k ∧ q.2 < p.2 + k) ∨
  (q.2 + k = p.2 ∧ p.1 ≤ q.1 + k ∧ q.1 < p.1 + k)

/-- The natural-number move relation is well founded by coordinate sum. -/
theorem IsMove.sum_lt (k : Nat) (p q : Nat × Nat) (h : IsMove k p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨hfixed, _, hbound⟩ | ⟨hfixed, _, hbound⟩ <;> omega

/-- The reverse of `IsMove` is well founded by the sum of the two piles.
    This is the induction principle used later to prove Grundy correctness. -/
theorem wellFounded_isMove_flip (k : Nat) :
    WellFounded (fun q p : Nat × Nat => IsMove k p q) := by
  have go : ∀ n : Nat, ∀ p : Nat × Nat, p.1 + p.2 = n →
      Acc (fun q p => IsMove k p q) p := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ p : Nat × Nat,
      p.1 + p.2 = n → Acc (fun q p => IsMove k p q) p) n ?_
    intro n ih p hp
    apply Acc.intro
    intro q hq
    have hsmaller : q.1 + q.2 < n := by
      have hs := IsMove.sum_lt k p q hq
      omega
    exact ih (q.1 + q.2) hsmaller q rfl
  exact ⟨fun p => go (p.1 + p.2) p rfl⟩

/-- Both players have exactly the legal Castle Nim moves. -/
def infiniteCastleGraph (k : Nat) : GameGraph (Nat × Nat) where
  moves _ p := {q | IsMove k p q}

instance (k : Nat) : (infiniteCastleGraph k).WellFounded where
  wf := Subrelation.wf (fun ⟨_, h⟩ => h) (wellFounded_isMove_flip k)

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

def ridgeOffset (pos n base : Int) : Int :=
  max base (pos+n+n%2+(if pos≤4 ∧ n≤2 then 2 else 0))

def stripBaseOffset (g n : Int) : Int :=
  if n ≤ 5 then n - 5 + max g 5 else n - 5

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

namespace Finite

def boundaryStripValue (c r s : Int) : Int := if r≤s then 1 else max (3+c+s) (r+1)

def boundaryValueInt (k c a b : Int) : Int :=
  if a/k=2 ∧ b/k=3 then boundaryStripValue c (a%k) (b%k)
  else if a/k=3 ∧ b/k=2 then boundaryStripValue c (b%k) (a%k)
  else infiniteGrundyFormulaInt k a b

def boundaryValue (k c a b : Nat) : Nat := (boundaryValueInt k c a b).toNat

end Finite

def finiteGrundyFormula (k N a b : Nat) : Nat :=
  if 2≤k ∧ N=3*k+1 then Finite.boundaryValue k 0 a b
  else if 4≤k ∧ N=3*k+2 then Finite.boundaryValue k 1 a b
  else infiniteGrundyFormula k a b

/-- The infinite-board Grundy nimber is the finite nimber given by the explicit infinite-board formula. -/
theorem grundy_infiniteCastleGame (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IGame.Impartial.grundy (infiniteCastleGame k p) = Nimber.of (infiniteGrundyFormula k p.1 p.2) := by
  sorry

/-- The formula is correct at every position outside the two exceptional families. -/
theorem grundy_finiteCastleGame_eq_infiniteGrundyFormula (k N : Nat) (hk : 0 < k)
    (hN : ¬ ((2 ≤ k ∧ N = 3*k+1) ∨ (4 ≤ k ∧ N = 3*k+2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  sorry

/-- Each exceptional board has a position where the formula gives the wrong Grundy nimber. -/
theorem exists_grundy_finiteCastleGame_ne_infiniteGrundyFormula (k N : Nat)
    (hN : (2 ≤ k ∧ N = 3*k+1) ∨ (4 ≤ k ∧ N = 3*k+2)) :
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
  ((2 ≤ k ∧ N = 3*k+1) ∨ (4 ≤ k ∧ N = 3*k+2)) ∧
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
