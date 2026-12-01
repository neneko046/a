import CombinatorialGames.Game.Graph
import CombinatorialGames.Game.Impartial.Grundy

/-! Castle Nim on the infinite board, with zero-based coordinates. -/

namespace CastleNim

/-- A move on zero-based natural-number coordinates. -/
def IsMove (k : Nat) (p q : Nat × Nat) : Prop :=
  (q.1 + k = p.1 ∧ p.2 ≤ q.2 + k ∧ q.2 < p.2 + k) ∨
  (q.2 + k = p.2 ∧ p.1 ≤ q.1 + k ∧ q.1 < p.1 + k)

/-- The natural-number move relation is well founded by coordinate sum. -/
theorem isMove_sum_lt (k : Nat) (p q : Nat × Nat) (h : IsMove k p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨hfixed, _, hbound⟩ | ⟨hfixed, _, hbound⟩ <;> omega

/-- The reverse of `IsMove` is well founded by the sum of the two piles.
    This is the induction principle used later to prove Grundy correctness. -/
theorem isMove_wellFounded (k : Nat) :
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
      have hs := isMove_sum_lt k p q hq
      omega
    exact ih (q.1 + q.2) hsmaller q rfl
  exact ⟨fun p => go (p.1 + p.2) p rfl⟩

/-- Both players have exactly the legal Castle Nim moves. -/
def castleGraph (k : Nat) : GameGraph (Nat × Nat) where
  moves _ p := {q | IsMove k p q}

instance (k : Nat) : (castleGraph k).WellFounded where
  wf := Subrelation.wf (fun ⟨_, h⟩ => h) (isMove_wellFounded k)

/-- The impartial game at a zero-based position on the infinite board. -/
noncomputable def castleGame (k : Nat) (p : Nat × Nat) : IGame.{0} :=
  (castleGraph k).toIGame p

instance (k : Nat) (p : Nat × Nat) : IGame.Impartial (castleGame k p) :=
  (castleGraph k).impartial_toIGame rfl p

/-- The move graph on an `N × N` board. The position type enforces both bounds. -/
def finiteGraph (k N : Nat) : GameGraph (Fin N × Fin N) where
  moves _ p := {q | IsMove k (p.1.val, p.2.val) (q.1.val, q.2.val)}

instance (k N : Nat) : (finiteGraph k N).WellFounded where
  wf := Subrelation.wf
    (fun ⟨_, h⟩ => isMove_sum_lt k _ _ h)
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

/-- The impartial game at a zero-based position on a finite board. -/
noncomputable def finiteGame (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteGraph k N).toIGame p

instance (k : Nat) {N : Nat} (p : Fin N × Fin N) : IGame.Impartial (finiteGame k p) :=
  (finiteGraph k N).impartial_toIGame rfl p

/-- The C++ `stripE(k,q,r,s)` auxiliary formula, before adding 4. -/
def candidateStrip (k q r s : Int) : Int :=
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

/-- The `u = 1` branch of the original C++ function. -/
def candidateQuotientOne (k v r s : Int) : Int :=
  if v = 1 then max r s + 2
  else if v = 2 then
    if r = 0 ∧ s = 0 then k + 2
    else if s ≤ 1 ∧ r > s then k + 3 - s
    else if r > s then s + 1 else 2
  else if v = 3 ∧ s = 2 ∧ k ≥ 4 then 4
  else 2 * (1 % 2) + (if s = 0 then (1 + v) % 2 else 1 - (1 + v) % 2)

/-- The Castle Nim candidate on zero-based coordinates. -/
def candidateValue (k a b : Nat) : Nat :=
  let step : Int := k
  let small := min (a : Int) (b : Int)
  let large := max (a : Int) (b : Int)
  let u := small / step
  let v := large / step
  let r := small % step
  let s := large % step
  let value :=
    if u = 1 then candidateQuotientOne step v r s
    else if v = u + 1 ∧ r > s then
      if u = 0 then s + 2 else 4 + candidateStrip step u r s
    else 2 * (u % 2) + ((u + v) % 2)
  value.toNat

/-- The infinite-board Grundy nimber is the finite nimber given by the candidate formula. -/
theorem grundy_eq_candidate (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IGame.Impartial.grundy (castleGame k p) = Nimber.of (candidateValue k p.1 p.2) := by
  sorry

/-- The formula is correct at every position outside the two exceptional families. -/
theorem finite_grundy_eq_candidate (k N : Nat) (hk : 0 < k)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteGame k p) =
      Nimber.of (candidateValue k p.1.val p.2.val) := by
  sorry

/-- Each exceptional board has a position where the formula gives the wrong Grundy nimber. -/
theorem finite_grundy_ne_candidate (k N : Nat)
    (hN : (2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) :
    ∃ p : Fin N × Fin N, IGame.Impartial.grundy (finiteGame k p) ≠
      Nimber.of (candidateValue k p.1.val p.2.val) := by
  sorry

end CastleNim
