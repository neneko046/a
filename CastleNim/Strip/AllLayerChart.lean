import CastleNim.FormulaChart
import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

/-- The same normalized chart represents the actual formula even after the transient layers. -/
theorem stripOffset_eq_chordOffset_all (k q r s : Int) (hk : 5≤k) (hq : 2≤q)
    (hs : 0≤s) (hrs : s<r) (hr : r<k) :
    stripOffset k q r s = chordOffset k q (q-s-3) (q-r-4) := by
  rw [stripOffset_eq_normalizedLayer k q r s hq hs hrs hr]
  rw [show q-r-4=q-s-3-(r-s+1) by omega]
  unfold chordOffset
  rw [← Stationary.normalizeStrip_eq_onRepresentatives (orderedChordOffset k q) k _ _ (by omega) (by omega) (by omega)]
  let L := k+2
  let z := (q-s-3)%L
  let h := r-s+1
  let p := if z<h then z else z-h
  let g := if z<h then L-h else h
  let n := L-p-g
  have hz0 : 0≤z := Int.emod_nonneg _ (by dsimp [L]; omega)
  have hz1 : z<L := Int.emod_lt_of_pos _ (by dsimp [L]; omega)
  have hp : 0≤p := by dsimp [p]; split <;> omega
  have hg : 2≤g := by dsimp [g,h,L]; split <;> omega
  have hn : 1≤n := by dsimp [n,p,g]; split <;> omega
  have hsum : p+g+n=k+2 := by dsimp [n,L]; omega
  change normalizedLayer k q p g n = orderedChordOffset k q p (p+g)
  unfold normalizedLayer
  simp only [show ¬ (k=4 ∧ q=2 ∧ p=1 ∧ g=3) by omega]
  exact stripOffsetFromNormalized_eq_orderedChordOffset k q p g n (q-2-p) hk hq hp hg hn hsum (by omega)

end CastleNim.Strip.Chord
