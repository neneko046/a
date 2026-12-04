import CastleNim.Formula

namespace CastleNim

/-- A layer label depending only on the normalized chord and layer number. -/
def normalizedLayer (k q p g n : Int) : Int :=
  stripOffsetFromNormalized k p g (k=4 ∧ q=2 ∧ p=1 ∧ g=3)
    (stripPositiveOffset k q (q-2-p) p g n)

/-- Valid strip labels need no raw coordinate after normalization. -/
theorem stripOffset_eq_normalizedLayer (k q r s : Int) (hq : 2≤q)
    (hs : 0≤s) (hrs : s<r) (hr : r<k) :
    stripOffset k q r s = normalizeStrip k (q-s-3) (r-s+1) (normalizedLayer k q) := by
  let L := k+2
  let raw := q-s-3
  let h := r-s+1
  let z := raw%L
  let p := if z<h then z else z-h
  let g := if z<h then L-h else h
  let n := L-p-g
  have hz0 : 0≤z := Int.emod_nonneg _ (by dsimp [L]; omega)
  have hz1 : z<L := Int.emod_lt_of_pos _ (by dsimp [L]; omega)
  have hp : 0≤p := by dsimp [p]; split <;> omega
  have hn : 1≤n := by dsimp [n,p,g]; split <;> omega
  have hw (hq7 : q≤6) : raw<0 ↔ q-2-p<0 := by
    have hz : z = if raw<0 then raw+L else raw := emod_centered L raw (by dsimp [L,raw]; omega) (by dsimp [L,raw]; omega)
    by_cases hneg : raw<0
    · rw [ite_eq_left hneg] at hz
      have hzh : ¬ z<h := by dsimp [raw,L,h] at hz; omega
      simp only [p,ite_eq_right hzh]
      dsimp [raw,L,h] at *; omega
    · rw [ite_eq_right hneg] at hz
      dsimp [p]; split <;> dsimp [raw,L,h] at * <;> omega
  have hspecial : (k=4 ∧ q=2 ∧ r=3 ∧ s=1) ↔ (k=4 ∧ q=2 ∧ p=1 ∧ g=3) := by
    by_cases H : k=4 ∧ q=2
    · obtain ⟨hk4,hq2⟩ := H
      have hz : z = raw+L := emod_negative L raw (by dsimp [L,raw]; omega) (by dsimp [raw]; omega)
      have hzh : ¬ z<h := by dsimp [raw,L,h] at hz; omega
      simp only [p,g,ite_eq_right hzh,hk4,hq2,true_and]
      dsimp [raw,L,h] at *; omega
    · omega
  have hbase : (n>5 ∨ raw<0 ∧ q≤3) ↔ (n>5 ∨ q-2-p<0 ∧ q≤3) := by
    by_cases hq3 : q≤3
    · rw [hw (by omega)]
    · omega
  have hridge : (g=6 ∧ raw<0 ∧ q+n≤7) ↔ (g=6 ∧ q-2-p<0 ∧ q+n≤7) := by
    by_cases hq6 : q≤6
    · rw [hw hq6]
    · omega
  rw [stripOffset_eq_normalized]
  change stripOffsetFromNormalized k p g (k=4 ∧ q=2 ∧ r=3 ∧ s=1)
    (stripPositiveOffset k q raw p g n) = normalizedLayer k q p g n
  unfold normalizedLayer stripPositiveOffset
  simp only [hspecial,hbase,hridge]

end CastleNim
