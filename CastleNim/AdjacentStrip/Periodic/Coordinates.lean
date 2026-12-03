import CastleNim.AdjacentStrip.Periodic.Offsets
import CastleNim.Arithmetic

namespace CastleNim.AdjacentStrip.Periodic

theorem onRepresentatives_comm (k : Int) (f : Int → Int → Int) (x y : Int) :
    onRepresentatives k f x y = onRepresentatives k f y x := by
  simp only [onRepresentatives, Int.min_comm, Int.max_comm]

theorem onRepresentatives_add_period_right (k : Int) (f : Int → Int → Int) (x y : Int) :
    onRepresentatives k f x (y+(k+2)) = onRepresentatives k f x y := by
  unfold onRepresentatives
  rw [← Int.emod_eq_add_self_emod]

theorem onRepresentatives_add_offsets_emod (k : Int) (f : Int → Int → Int) (t a b : Int) :
    onRepresentatives k f (t+a) (t+b) =
      onRepresentatives k f (t%(k+2)+a) (t%(k+2)+b) := by
  unfold onRepresentatives
  simp only [Int.emod_add_emod]

theorem offset_comm (k x y : Int) : offset k x y = offset k y x :=
  onRepresentatives_comm k _ x y

theorem offset_add_period_right (k x y : Int) : offset k x (y+(k+2)) = offset k x y :=
  onRepresentatives_add_period_right k _ x y

theorem offset_add_offsets_emod (k t a b : Int) :
    offset k (t+a) (t+b) = offset k (t%(k+2)+a) (t%(k+2)+b) :=
  onRepresentatives_add_offsets_emod k _ t a b

-- Source and successor labels can differ; only their common circular normalization matters.
theorem offsetMex_emod_iff (f g : Int → Int → Int) (k t h : Int)
    (hf : ∀ t a b : Int, f (t+a) (t+b) = f (t%(k+2)+a) (t%(k+2)+b))
    (hg : ∀ t a b : Int, g (t+a) (t+b) = g (t%(k+2)+a) (t%(k+2)+b)) :
    OffsetMex k h (f t (t-h)) (fun j => g (t-h-1) (t-h-1+j)) (fun j => g (t-1) (t-1-j)) ↔
    OffsetMex k h (f (t%(k+2)) (t%(k+2)-h))
      (fun j => g (t%(k+2)-h-1) (t%(k+2)-h-1+j)) (fun j => g (t%(k+2)-1) (t%(k+2)-1-j)) := by
  have hc : f t (t-h) = f (t%(k+2)) (t%(k+2)-h) := by
    simpa only [Int.add_zero, Int.sub_eq_add_neg] using hf t 0 (-h)
  have ha (j : Int) : g (t-h-1) (t-h-1+j) =
      g (t%(k+2)-h-1) (t%(k+2)-h-1+j) := by
    calc
      _ = g (t+(-h-1)) (t+(-h-1+j)) := by congr 1 <;> omega
      _ = g (t%(k+2)+(-h-1)) (t%(k+2)+(-h-1+j)) := hg t (-h-1) (-h-1+j)
      _ = _ := by congr 1 <;> omega
  have hb (j : Int) : g (t-1) (t-1-j) = g (t%(k+2)-1) (t%(k+2)-1-j) := by
    calc
      _ = g (t+(-1)) (t+(-1-j)) := by congr 1 <;> omega
      _ = g (t%(k+2)+(-1)) (t%(k+2)+(-1-j)) := hg t (-1) (-1-j)
      _ = _ := by congr 1 <;> omega
  simp only [OffsetMex, HitsOffset, hc, ha, hb]

theorem mexAt_emod_iff (f : Int → Int → Int) (k t h : Int)
    (hoff : ∀ t a b : Int, f (t+a) (t+b) = f (t%(k+2)+a) (t%(k+2)+b)) :
    MexAt f k (t%(k+2)) h ↔ MexAt f k t h :=
  (offsetMex_emod_iff f f k t h hoff hoff).symm

theorem normalizeStrip_eq_onRepresentatives (f : Int → Int → Int) (k raw h : Int)
    (hk : 0 < k) (hhlo : 2 ≤ h) (hhhi : h ≤ k) :
    normalizeStrip k raw h (fun p g _ => f p (p+g)) =
      Periodic.onRepresentatives k f raw (raw-h) := by
  let L := k+2
  let z := raw%L
  have hL : 0 < L := by dsimp [L]; omega
  have hz0 : 0 ≤ z := Int.emod_nonneg raw (by omega)
  have hzU : z < L := Int.emod_lt_of_pos raw hL
  have hmod : (raw-h)%L = (z-h)%L := by
    exact (Int.emod_sub_emod raw L h).symm
  change f (if z < h then z else z-h)
     ((if z < h then z else z-h)+(if z < h then L-h else h)) =
     f (min z ((raw-h)%L)) (max z ((raw-h)%L))
  rw [hmod, emod_centered L (z-h) (by omega) (by omega)]
  by_cases hz : z < h
  · simp only [ite_eq_left hz, ite_eq_left (show z-h<0 by omega)]
    congr 1 <;> omega
  · simp only [ite_eq_right hz, ite_eq_right (show ¬ z-h<0 by omega)]
    congr 1 <;> omega

end CastleNim.AdjacentStrip.Periodic
