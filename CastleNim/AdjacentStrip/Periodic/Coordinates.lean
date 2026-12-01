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

theorem bandModelOffset_comm (k x y : Int) : bandModelOffset k x y = bandModelOffset k y x :=
  onRepresentatives_comm k _ x y

theorem bandModelOffset_add_period_right (k x y : Int) :
    bandModelOffset k x (y+(k+2)) = bandModelOffset k x y :=
  onRepresentatives_add_period_right k _ x y

theorem offset_comm (k x y : Int) : offset k x y = offset k y x :=
  onRepresentatives_comm k _ x y

theorem offset_add_period_right (k x y : Int) : offset k x (y+(k+2)) = offset k x y :=
  onRepresentatives_add_period_right k _ x y

theorem offset_add_offsets_emod (k t a b : Int) :
    offset k (t+a) (t+b) = offset k (t%(k+2)+a) (t%(k+2)+b) :=
  onRepresentatives_add_offsets_emod k _ t a b

theorem bandModelOffset_add_period_left (k x y : Int) :
    bandModelOffset k (x+(k+2)) y = bandModelOffset k x y := by
  rw [bandModelOffset_comm k (x+(k+2)) y, bandModelOffset_add_period_right, bandModelOffset_comm]

private theorem swap_current (k t h : Int) :
    bandModelOffset k (t-h) (t-h-(k+2-h)) = bandModelOffset k t (t-h) := by
  calc
    _ = bandModelOffset k (t-(k+2)) (t-h) := by
      rw [bandModelOffset_comm k (t-h)]
      congr 1 <;> omega
    _ = bandModelOffset k (t-(k+2)+(k+2)) (t-h) := (bandModelOffset_add_period_left k _ _).symm
    _ = _ := by congr 1 <;> omega

private theorem swap_first_offset (k t h j : Int) :
    bandModelOffset k (t-h-(k+2-h)-1) (t-h-(k+2-h)-1+j) =
      bandModelOffset k (t-1) (t-1-(k+2-j)) := by
  calc
    _ = bandModelOffset k (t-1-(k+2)) (t-1-(k+2-j)) := by congr 1 <;> omega
    _ = bandModelOffset k (t-1-(k+2)+(k+2)) (t-1-(k+2-j)) := (bandModelOffset_add_period_left k _ _).symm
    _ = _ := by congr 1 <;> omega

private theorem swap_second_offset (k t h j : Int) :
    bandModelOffset k (t-h-1) (t-h-1-j) =
      bandModelOffset k (t-h-1) (t-h-1+(k+2-j)) := by
  calc
    _ = bandModelOffset k (t-h-1) (t-h-1-j+(k+2)) := (bandModelOffset_add_period_right k _ _).symm
    _ = _ := by congr 1 <;> omega

theorem mexAt_swap_raw_iff (k t h : Int) :
    MexAt (bandModelOffset k) k (t-h) (k+2-h) ↔ MexAt (bandModelOffset k) k t h := by
  unfold MexAt OffsetMex HitsOffset
  simp only [swap_current k t h, swap_first_offset k t h, swap_second_offset k t h]
  constructor
  · rintro ⟨ha,hb,hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj0 hj1
      have H := hb (k+2-j) (by omega) (by omega)
      rwa [show k+2-(k+2-j)=j by omega] at H
    · intro j hj0 hj1
      have H := ha (k+2-j) (by omega) (by omega)
      rwa [show k+2-(k+2-j)=j by omega] at H
    · intro m hm0 hm1
      rcases hw m hm0 hm1 with ⟨j,hj0,hj1,hv⟩ | ⟨j,hj0,hj1,hv⟩
      · exact Or.inr ⟨k+2-j, by omega, by omega, hv⟩
      · exact Or.inl ⟨k+2-j, by omega, by omega, hv⟩
  · rintro ⟨ha,hb,hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj0 hj1
      exact hb (k+2-j) (by omega) (by omega)
    · intro j hj0 hj1
      exact ha (k+2-j) (by omega) (by omega)
    · intro m hm0 hm1
      rcases hw m hm0 hm1 with ⟨j,hj0,hj1,hv⟩ | ⟨j,hj0,hj1,hv⟩
      · exact Or.inr ⟨k+2-j, by omega, by omega, by simpa only [show k+2-(k+2-j)=j by omega] using hv⟩
      · exact Or.inl ⟨k+2-j, by omega, by omega, by simpa only [show k+2-(k+2-j)=j by omega] using hv⟩

theorem bandModelOffset_add_offsets_emod (k t a b : Int) :
    bandModelOffset k (t+a) (t+b) =
      bandModelOffset k (t % (k+2)+a) (t % (k+2)+b) :=
  onRepresentatives_add_offsets_emod k _ t a b

theorem mexAt_emod_iff (f : Int → Int → Int) (k t h : Int)
    (hoff : ∀ t a b : Int, f (t+a) (t+b) = f (t%(k+2)+a) (t%(k+2)+b)) :
    MexAt f k (t%(k+2)) h ↔ MexAt f k t h := by
  have hc : f t (t-h) = f (t%(k+2)) (t%(k+2)-h) := by
    simpa only [Int.add_zero, Int.sub_eq_add_neg] using hoff t 0 (-h)
  have ha (j : Int) : f (t-h-1) (t-h-1+j) =
      f (t%(k+2)-h-1) (t%(k+2)-h-1+j) := by
    calc
      _ = f (t+(-h-1)) (t+(-h-1+j)) := by congr 1 <;> omega
      _ = f (t%(k+2)+(-h-1)) (t%(k+2)+(-h-1+j)) := hoff t (-h-1) (-h-1+j)
      _ = _ := by congr 1 <;> omega
  have hb (j : Int) : f (t-1) (t-1-j) = f (t%(k+2)-1) (t%(k+2)-1-j) := by
    calc
      _ = f (t+(-1)) (t+(-1-j)) := by congr 1 <;> omega
      _ = f (t%(k+2)+(-1)) (t%(k+2)+(-1-j)) := hoff t (-1) (-1-j)
      _ = _ := by congr 1 <;> omega
  unfold MexAt OffsetMex HitsOffset
  simp only [hc, ha, hb]

theorem mexAt_swap_iff (k t h : Int) :
    MexAt (bandModelOffset k) k t h ↔ MexAt (bandModelOffset k) k ((t-h) % (k+2)) (k+2-h) :=
  ((mexAt_emod_iff (bandModelOffset k) k (t-h) (k+2-h) (bandModelOffset_add_offsets_emod k)).trans (mexAt_swap_raw_iff k t h)).symm

end CastleNim.AdjacentStrip.Periodic
