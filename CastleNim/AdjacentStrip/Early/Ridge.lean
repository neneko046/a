import CastleNim.AdjacentStrip.Early.Value
import CastleNim.AdjacentStrip.Offsets

namespace CastleNim.AdjacentStrip.Early

theorem strip_offset_positive_ridge (k q r s : Int) (hk : 5 ≤ k)
    (hq0 : 5 ≤ q) (hq1 : q ≤ 7) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hb : q-2 ≤ s) (hsmall : s ≤ q+1) (hridge : r-s=5) :
    candidateStrip k q r s =
      if s≤4 then (if q≤5 then max (q+2) (k-4+q%2)
                   else k-4+(if k+q-r-2=5 then 2 else 0))
      else k-4+(s-q+3)%2 := by
  rw [candidateStrip_eq_earlyOffset k q r s hk (by omega) hq1 hs hrs hrk,
    ite_eq_left (show q-s-3<0 by omega)]
  unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem strip_no_hit_positive_ridge (k q r s : Int) (hk : 5 ≤ k)
    (hq0 : 5 ≤ q) (hq1 : q ≤ 7) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hb : q-2 ≤ s) (hsmall : s ≤ q+1) (hridge : r-s=5) :
    (∀ j : Int, 2 ≤ j → j ≤ r-s+1 → firstSuccessorOffset k q r j ≠ candidateStrip k q r s) ∧
    (∀ j : Int, r-s+1 ≤ j → j ≤ k → secondSuccessorOffset k q s j ≠ candidateStrip k q r s) := by
  have hc := strip_offset_positive_ridge k q r s hk hq0 hq1 hs hrs hrk hb hsmall hridge
  constructor
  · intro j hj0 hj1
    unfold firstSuccessorOffset
    rw [hc, candidateStrip_eq_earlyOffset k (q-1) r (r+1-j) hk (by omega) (by omega) (by omega) (by omega) hrk]
    unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    repeat' first | omega | split
  · intro j hj0 hj1
    unfold secondSuccessorOffset
    rw [hc]
    by_cases hband : j≤k-s
    · rw [ite_eq_left hband, candidateStrip_eq_earlyOffset k (q-1) (s+j-1) s hk (by omega) (by omega) hs (by omega) (by omega)]
      unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      repeat' first | omega | split
    · rw [ite_eq_right hband, candidateStrip_eq_earlyOffset k q s (s+j-1-k) hk (by omega) hq1 (by omega) (by omega) (by omega)]
      unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      repeat' first | omega | split

/- The high move at `q-3` gives zero; the first move at `m+q+1` inverts
   the tail formula. The isolated value `s-q+4` uses the high move at `q-4`.
   The regular formula is inverted by `m+q-4` (first move) and `m+q`
   (low move). The upper range uses `m-k+q` (high move), except for the
   single tuple using `q-5`. -/
theorem strip_witness_positive_ridge (k q r s m : Int) (hk : 5 ≤ k)
    (hq0 : 5 ≤ q) (hq1 : q ≤ 7) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hb : q-2 ≤ s) (hsmall : s ≤ q+1) (hridge : r-s=5)
    (hm0 : 0 ≤ m) (hm : m < candidateStrip k q r s) : StripHits k q r s m := by
  rw [strip_offset_positive_ridge k q r s hk hq0 hq1 hs hrs hrk hb hsmall hridge] at hm
  by_cases hz : m=0
  · apply strip_hit_high_coord k q r s m (q-3) hrk (by omega) (by omega)
    exact ((strip_offset_zero_iff k q s (q-3) hk (by omega) hq1 (by omega) (by omega) (by omega)).2 (Or.inl rfl)).trans hz.symm
  · by_cases ha : m<r-q-1
    · apply strip_hit_first_move k q r s m (m+q+1) (by omega) (by omega)
      rw [strip_offset_tail k (q-1) r (m+q+1) hk (by omega) (by omega) (by omega) (by omega) hrk]
      omega
    · by_cases he : m=s-q+4
      · apply strip_hit_high_coord k q r s m (q-4) hrk (by omega) (by omega)
        rw [candidateStrip_eq_earlyOffset k q s (q-4) hk (by omega) hq1 (by omega) (by omega) (by omega)]
        unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
        simp (disch := omega) only [ite_eq_left, ite_eq_right]
        omega
      · by_cases hf : m≤5
        · apply strip_hit_first_move k q r s m (m+q-4) (by omega) (by omega)
          rw [strip_offset_positive_regular k (q-1) r (m+q-4) hk (by omega) (by omega)
            (by omega) (by omega) hrk (by omega) (by omega) (by omega)]
          omega
        · by_cases hl : m<k-q
          · apply strip_hit_low_coord k q r s m (m+q) hs (by omega) (by omega)
            rw [strip_offset_positive_regular k (q-1) (m+q) s hk (by omega) (by omega)
              hs (by omega) (by omega) (by omega) (by omega) (by omega)]
            omega
          · by_cases hh : m≤k-5
            · apply strip_hit_high_coord k q r s m (m-k+q) hrk (by omega) (by omega)
              rw [candidateStrip_eq_earlyOffset k q s (m-k+q) hk (by omega) hq1 (by omega) (by omega) (by omega)]
              unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
              simp (disch := omega) only [ite_eq_left, ite_eq_right]
              repeat' first | omega | split
            · by_cases hexc : q=6 ∧ s=4 ∧ k=10 ∧ m=6
              · apply strip_hit_high_coord k q r s m (q-5) hrk (by omega) (by omega)
                rw [candidateStrip_eq_earlyOffset k q s (q-5) hk (by omega) hq1 (by omega) (by omega) (by omega)]
                rcases hexc with ⟨rfl,rfl,rfl,rfl⟩
                decide
              · apply strip_hit_first_move k q r s m s (by omega) hrs
                rw [candidateStrip_eq_earlyOffset k (q-1) r s hk (by omega) (by omega) hs hrs hrk]
                unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
                simp (disch := omega) only [ite_eq_left, ite_eq_right]
                repeat' first | omega | split | split at hm

end CastleNim.AdjacentStrip.Early
