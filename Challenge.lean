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

/-!
## Closed Grundy formulas

The quotient/remainder chart uses opening layers and rotating circular bands.
All functions are explicit, with no recursion or search.
-/

namespace ClosedForm

/-- The first two strip layers use the original remainders, not circular endpoints. -/
def opening (k q r s : Int) : Int :=
  if k ≤ 3 then
    if q = 2 then 2*s else if s = 0 then 1 else 0
  else if k = 4 then
    if q = 2 then (if s = 1 then 3 else 1+s/2)
    else if s = 2 then 3 else s
  else
    let t := s+3-q
    if t = 0 then 0 else if t ≤ 5 then max t (r-q-1) else t-5

/-- The six-gap ridge: a short transient followed by even-height bands. -/
def sixGap (q p n : Int) : Int :=
  if q ≤ p+1 ∧ q+n ≤ 7 then
    if q ≤ 5 then max (q+2) (p+n+q%2)
    else p+n+(if p = 5 then 2 else 0)
  else p+(if p ≤ 4 then 4 else n+n%2)

/-- For layers four onward, the positive margins give the regular bands. -/
def mature (k q p g n : Int) : Int :=
  if k ≤ 3 then
    if p = 0 then 1 else if k = 3 ∧ p = 1 ∧ g = 2 then 2 else 0
  else if p = 0 then 0
  else if k = 4 ∧ g = 2 then 1+p%3
  else if n > 5 then n-5
  else if p = 1 ∨ g ≤ 5 then n
  else if n ≤ 4 ∧ g = 6 then sixGap q p n
  else if n ≤ 4 ∧ p = 2 then max (n+g-5) 6
  else n+g-5

/-- The closed strip offset, using circular distances only in mature layers. -/
def strip (k q r s : Int) : Int :=
  if q ≤ 3 then opening k q r s else
    let L := k+2
    let x := (q-s-3)%L
    let y := (q-r-4)%L
    let p := min x y
    let g := max x y-p
    mature k q p g (L-max x y)


/-- The exceptional quotient-one row, with its tail given by parity. -/
def quotientOne (k v r s : Int) : Int :=
  if v = 1 then max r s+2
  else if v = 2 then
    if r = 0 ∧ s = 0 then k+2
    else if s ≤ 1 ∧ r > s then k+3-s
    else if r > s then s+1 else 2
  else if v = 3 ∧ s = 2 ∧ k ≥ 4 then 4
  else 2+(v+(if s = 0 then 1 else 0))%2

/-- Closed label for the ordered quotient/remainder pair. -/
def block (k u v r s : Int) : Int :=
  if u = 1 then quotientOne k v r s
  else if v = u+1 ∧ r > s then
    if u = 0 then s+2 else 4+strip k u r s
  else 2*(u%2)+(u+v)%2

/-- Closed form on the infinite board, for positive k. -/
def infiniteFormula (k a b : Nat) : Nat :=
  let x : Int := min a b
  let y : Int := max a b
  (block k (x/k) (y/k) (x%k) (y%k)).toNat

/-- Closed form on the finite board: only the exceptional strip is replaced. -/
def finiteFormula (k N a b : Nat) : Nat :=
  let x : Int := min a b
  let y : Int := max a b
  if ((2 ≤ k ∧ N = 3*k+1) ∨ (4 ≤ k ∧ N = 3*k+2)) ∧ x/k = 2 ∧ y/k = 3 then
    let r := x%k
    let s := y%k
    let c : Int := (N : Int)-3*k-1
    (if r ≤ s then 1 else max (3+c+s) (r+1)).toNat
  else infiniteFormula k a b

end ClosedForm

/-- The infinite-board Grundy nimber is given by the explicit infinite-board formula. -/
theorem grundy_infiniteCastleGame (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IGame.Impartial.grundy (infiniteCastleGame k p) =
      Nimber.of (ClosedForm.infiniteFormula k p.1 p.2) := by
  sorry

/-- The formula is correct at every position outside the two exceptional families. -/
theorem grundy_finiteCastleGame_eq_infiniteGrundyFormula (k N : Nat) (hk : 0 < k)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (ClosedForm.infiniteFormula k p.1.val p.2.val) := by
  sorry

/-- Each exceptional board has a position where the formula gives the wrong Grundy nimber. -/
theorem exists_grundy_finiteCastleGame_ne_infiniteGrundyFormula (k N : Nat)
    (hN : (2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) :
    ∃ p : Fin N × Fin N, IGame.Impartial.grundy (finiteCastleGame k p) ≠
      Nimber.of (ClosedForm.infiniteFormula k p.1.val p.2.val) := by
  sorry

/-- Closed Grundy formula for every finite board, including exceptional sizes. -/
theorem grundy_finiteCastleGame (k N : Nat) (hk : 0 < k)
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (ClosedForm.finiteFormula k N p.1.val p.2.val) := by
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
