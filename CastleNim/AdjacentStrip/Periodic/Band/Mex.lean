import CastleNim.AdjacentStrip.Periodic.Coordinates
import CastleNim.AdjacentStrip.Periodic.Band.NoHit
import CastleNim.AdjacentStrip.Periodic.Band.Witness

namespace CastleNim.AdjacentStrip.Periodic

theorem mexAt_ordered_bands (k p h : Int) (hp : 0 ≤ p) (hh : 2 ≤ h)
    (hhk : h ≤ k) (ht : p+h < k+2) : MexAt (bandModelOffset k) k (p+h) h := by
  let n := k+2-p-h
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hc : bandModelOffset k (p+h) p = bandOffset p h n := by
    rw [bandModelOffset_comm, bandModelOffset_ordered k p (p+h) hp (by omega) ht]
    congr 1 <;> (try dsimp [n]) <;> omega
  have ha (j : Int) (hj : 2 ≤ j) (hjh : j ≤ h) (hp1 : 1 ≤ p) :
      bandModelOffset k (p-1) (p-1+j) = bandOffset (p-1) j (n+h+1-j) := by
    rw [bandModelOffset_ordered k (p-1) (p-1+j) (by omega) (by omega) (by omega)]
    congr 1 <;> (try dsimp [n]) <;> omega
  have ha0 (j : Int) (hj : 2 ≤ j) (hjh : j ≤ h) (hp0 : p=0) :
      bandModelOffset k (p-1) (p-1+j) = bandOffset (j-1) (h+n-j) 1 := by
    rw [hp0, ← bandModelOffset_add_period_left k (0-1) (0-1+j), bandModelOffset_comm]
    rw [bandModelOffset_ordered k _ _ (by omega) (by omega) (by omega)]
    congr 1 <;> (try dsimp [n]) <;> omega
  have hbL (y : Int) (hy : 0 ≤ y) (hyU : y < p) :
      bandModelOffset k (p+h-1) y = bandOffset y (p+h-1-y) (n+1) := by
    rw [bandModelOffset_comm, bandModelOffset_ordered k y (p+h-1) hy (by omega) (by omega)]
    congr 1 <;> (try dsimp [n]) <;> omega
  have hbR (e : Int) (he : 1 ≤ e) (heU : e < n) :
      bandModelOffset k (p+h-1) (-e) = bandOffset (p+h-1) (n+1-e) e := by
    rw [← bandModelOffset_add_period_right k (p+h-1) (-e)]
    rw [bandModelOffset_ordered k _ _ (by omega) (by dsimp [n] at heU; omega) (by omega)]
    congr 1 <;> (try dsimp [n]) <;> omega
  simp only [MexAt, OffsetMex, HitsOffset]
  rw [show p+h-h=p by omega,hc]
  refine ⟨?_,?_,?_⟩
  · intro j hj hjh
    by_cases hz : p=0
    · rw [ha0 j hj hjh hz,hz]
      exact CastleNim.AdjacentStrip.Periodic.Band.ne_a_wrap h n j hj
    · rw [ha j hj hjh (by omega)]
      exact CastleNim.AdjacentStrip.Periodic.Band.ne_a p h n j (by omega) hh hn hj hjh
  · intro j hj hjK
    by_cases hjt : j < p+h
    · rw [hbL (p+h-1-j) (by omega) (by omega)]
      exact CastleNim.AdjacentStrip.Periodic.Band.ne_b_left p h n _ hp hn (by omega) (by omega)
    · rw [show p+h-1-j= -(j-(p+h-1)) by omega,
          hbR (j-(p+h-1)) (by omega) (by dsimp [n]; omega)]
      exact CastleNim.AdjacentStrip.Periodic.Band.ne_b_wrap p h n _ hp hh hn (by omega) (by dsimp [n]; omega)
  · intro m hm0 hm
    have hp1 : 1 ≤ p := by
      by_cases hz : p=0
      · simp [bandOffset,hz] at hm
        omega
      · omega
    rcases CastleNim.AdjacentStrip.Periodic.Band.witness p h n m hp hh hn hm0 hm with ⟨j,hj,hjh,hv⟩ | ⟨y,hy,hyU,hv⟩ | ⟨e,he,heU,hv⟩
    · exact Or.inl ⟨j,hj,hjh,(ha j hj hjh hp1).trans hv⟩
    · right
      refine ⟨p+h-1-y,by omega,by omega,?_⟩
      rw [show p+h-1-(p+h-1-y)=y by omega,hbL y hy hyU,hv]
    · right
      refine ⟨p+h-1+e,by omega,by dsimp [n] at heU; omega,?_⟩
      rw [show p+h-1-(p+h-1+e)= -e by omega,hbR e he heU,hv]

private theorem mex_ordered (k t h : Int)
    (ht : t < k+2) (hh0 : 2 ≤ h) (hh1 : h ≤ k) (hord : h ≤ t) : MexAt (bandModelOffset k) k t h := by
  simpa only [show t-h+h=t by omega] using
    mexAt_ordered_bands k (t-h) h (by omega) hh0 hh1 (by omega)

theorem mexAt_normalized (k t h : Int)
    (ht0 : 0 ≤ t) (ht1 : t < k+2) (hh0 : 2 ≤ h) (hh1 : h ≤ k) : MexAt (bandModelOffset k) k t h := by
  by_cases hord : h ≤ t
  · exact mex_ordered k t h ht1 hh0 hh1 hord
  · apply (mexAt_swap_iff k t h).mpr
    rw [emod_negative (k+2) (t-h) (by omega) (by omega)]
    exact mex_ordered k _ _ (by omega) (by omega) (by omega) (by omega)

end CastleNim.AdjacentStrip.Periodic

namespace CastleNim.AdjacentStrip.Periodic

private theorem mex_all_raw (k t h : Int)
    (hh0 : 2 ≤ h) (hh1 : h ≤ k) :
    MexAt (bandModelOffset k) k t h := by
  apply (mexAt_emod_iff (bandModelOffset k) k t h (bandModelOffset_add_offsets_emod k)).mp
  have hlen : 0 < k+2 := by omega
  exact mexAt_normalized k (t % (k+2)) h
    (Int.emod_nonneg t (by omega))
    (Int.emod_lt_of_pos t hlen) hh0 hh1

theorem mex_of_five_le (k t h : Int) (hk : 5 ≤ k) (hh0 : 2 ≤ h) (hh1 : h ≤ k) :
    MexAt (offset k) k t h := by
  simpa only [MexAt, OffsetMex, HitsOffset, offset_eq_bandModelOffset k _ _ hk] using mex_all_raw k t h hh0 hh1

end CastleNim.AdjacentStrip.Periodic
