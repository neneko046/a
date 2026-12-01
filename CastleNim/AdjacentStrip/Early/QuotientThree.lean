import CastleNim.AdjacentStrip.Early.Value
import CastleNim.AdjacentStrip.Offsets

namespace CastleNim.AdjacentStrip.Early

private theorem q_three_high_lower (k s t : Int) (hk : 5 ≤ k)
    (hs : s < k) (ht : 0 ≤ t) (hts : t < s) (hsmall : s ≤ 5) :
    candidateStrip k 3 s t = t := by
  rw [candidateStrip_quotient_three k s t hk ht hts hs]
  by_cases hz : t = 0
  · simp [hz]
  · simp only [ite_eq_right hz, ite_eq_left (show t ≤ 5 by omega)]
    omega

theorem strip_mex_q_three (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) : StripMexAt k 3 r s := by
  have hc := candidateStrip_quotient_three k r s hk hs hrs hrk
  refine ⟨?_,?_,?_⟩
  · intro j hj0 hj1
    unfold firstSuccessorOffset
    rw [hc, show (3:Int)-1=2 by decide,
      candidateStrip_quotient_two k r (r+1-j) hk (by omega) (by omega) hrk]
    split <;> split <;> (try split) <;> omega
  · intro j hj0 hj1
    unfold secondSuccessorOffset
    rw [hc]
    by_cases hband : j ≤ k-s
    · rw [ite_eq_left hband, show (3:Int)-1=2 by decide,
        candidateStrip_quotient_two k (s+j-1) s hk hs (by omega) (by omega)]
      split <;> split <;> (try split) <;> omega
    · rw [ite_eq_right hband, candidateStrip_quotient_three k s (s+j-1-k) hk (by omega) (by omega) (by omega)]
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · intro m hm0 hm
    rw [hc] at hm
    by_cases hz : s = 0
    · simp [hz] at hm
      omega
    · rw [ite_eq_right hz] at hm
      by_cases hsmall : s ≤ 5
      · rw [ite_eq_left hsmall] at hm
        by_cases hms : m < s
        · exact strip_hit_high_coord k 3 r s m m hrk hm0 hms
            (q_three_high_lower k s m hk (by omega) hm0 hms hsmall)
        · refine strip_hit_first_move k 3 r s m (m+4) (by omega) (by omega) ?_
          rw [show (3:Int)-1=2 by decide, candidateStrip_quotient_two k r (m+4) hk (by omega) (by omega) hrk,
            ite_eq_right (by omega : ¬ m+4 ≤ 4)]
          omega
      · rw [ite_eq_right hsmall] at hm
        by_cases hmz : m = 0
        · refine strip_hit_high_coord k 3 r s m 0 hrk (by omega) (by omega) ?_
          rw [candidateStrip_quotient_three k s 0 hk (by omega) (by omega) (by omega)]
          simp [hmz]
        · refine strip_hit_high_coord k 3 r s m (m+5) hrk (by omega) (by omega) ?_
          rw [candidateStrip_quotient_three k s (m+5) hk (by omega) (by omega) (by omega),
            ite_eq_right (by omega : ¬ m+5 = 0), ite_eq_right (by omega : ¬ m+5 ≤ 5)]
          omega

end CastleNim.AdjacentStrip.Early
