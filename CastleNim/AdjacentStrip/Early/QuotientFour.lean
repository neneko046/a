import CastleNim.AdjacentStrip.Early.QuotientThree
import CastleNim.AdjacentStrip.Early.Value
import CastleNim.AdjacentStrip.Offsets

namespace CastleNim.AdjacentStrip.Early

private def quotientFourOffset (k r s : Int) : Int :=
  if s = 0 then (if r ≤ 5 then r else r-5)
  else if s = 1 then 0
  else if s ≤ 6 then
    if r-s = 5 ∧ s ≤ 5 then (if s ≤ 4 then max 6 (k-4) else k-4)
    else max (r-5) (s-1)
  else s-6

private theorem candidateStrip_quotient_four (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    candidateStrip k 4 r s = quotientFourOffset k r s := by
  rw [candidateStrip_eq_earlyOffset k 4 r s hk (by omega) (by omega) hs hrs hrk]
  by_cases hz : s = 0
  · subst s
    rw [if_neg (show ¬ (4:Int)-0-3 < 0 by omega), if_pos (show (4:Int)<r+4 by omega)]
    unfold earlyOffset Periodic.bandOffset quotientFourOffset stripBaseOffset earlyRidgeOffset
    rw [if_pos (show (0:Int)=0 by rfl)]
    simp (disch := omega) only [if_pos, if_neg]
    repeat' first | omega | split
  · by_cases ho : s = 1
    · subst s
      rw [if_neg (show ¬ (4:Int)-1-3 < 0 by omega), if_pos (show (4:Int)<r+4 by omega)]
      simp [quotientFourOffset, earlyOffset]
    · rw [if_pos (show 4-s-3<0 by omega)]
      unfold earlyOffset Periodic.bandOffset quotientFourOffset stripBaseOffset earlyRidgeOffset
      simp (disch := omega) only [if_pos, if_neg]
      repeat' first | omega | split

private theorem strip_no_hit_q_four (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    (∀ j : Int, 2 ≤ j → j ≤ r-s+1 → firstSuccessorOffset k 4 r j ≠ candidateStrip k 4 r s) ∧
    (∀ j : Int, r-s+1 ≤ j → j ≤ k → secondSuccessorOffset k 4 s j ≠ candidateStrip k 4 r s) := by
  have hc := candidateStrip_quotient_four k r s hk hs hrs hrk
  constructor
  · intro j hj0 hj1
    unfold firstSuccessorOffset
    rw [hc, show (4:Int)-1=3 by decide, candidateStrip_quotient_three k r (r+1-j) hk (by omega) (by omega) hrk]
    unfold quotientFourOffset
    repeat' first | omega | split
  · intro j hj0 hj1
    unfold secondSuccessorOffset
    rw [hc]
    by_cases hb : j ≤ k-s
    · rw [if_pos hb, show (4:Int)-1=3 by decide,
          candidateStrip_quotient_three k (s+j-1) s hk hs (by omega) (by omega)]
      unfold quotientFourOffset
      repeat' first | omega | split
    · rw [if_neg hb, candidateStrip_quotient_four k s (s+j-1-k) hk (by omega) (by omega) (by omega)]
      unfold quotientFourOffset
      repeat' first | omega | split

private theorem strip_witness_q_four (k r s m : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm0 : 0 ≤ m) (hm : m < candidateStrip k 4 r s) :
    (∃ j : Int, 2 ≤ j ∧ j ≤ r-s+1 ∧ firstSuccessorOffset k 4 r j = m) ∨
    (∃ j : Int, r-s+1 ≤ j ∧ j ≤ k ∧ secondSuccessorOffset k 4 s j = m) := by
  rw [candidateStrip_quotient_four k r s hk hs hrs hrk] at hm
  unfold quotientFourOffset at hm
  by_cases hz : s = 0
  · rw [if_pos hz] at hm
    let t := if m = 0 ∨ r ≤ 5 then m else m+5
    have ht : 0 ≤ t ∧ t < r := by
      dsimp [t]
      split <;> split at hm <;> omega
    refine strip_hit_first_move k 4 r s m t (by omega) ht.2 ?_
    rw [show (4:Int)-1=3 by decide, candidateStrip_quotient_three k r t hk ht.1 ht.2 hrk]
    dsimp [t]
    repeat' first | omega | split | split at hm
  · rw [if_neg hz] at hm
    by_cases ho : s = 1
    · rw [if_pos ho] at hm
      omega
    · rw [if_neg ho] at hm
      by_cases ht : s ≤ 6
      · rw [if_pos ht] at hm
        by_cases hsmall : m < s-1
        · refine strip_hit_high_coord k 4 r s m (m+1) hrk (by omega) (by omega) ?_
          rw [candidateStrip_quotient_four k s (m+1) hk (by omega) (by omega) (by omega)]
          unfold quotientFourOffset
          by_cases hmz : m = 0
          · simp [hmz]
          · rw [if_neg (by omega : m+1 ≠ 0), if_neg (by omega : m+1 ≠ 1),
              if_pos (by omega : m+1 ≤ 6), if_neg (by omega : ¬ (s-(m+1)=5 ∧ m+1≤5))]
            omega
        · by_cases hg : r-s=5 ∧ s≤5
          · rw [if_pos hg] at hm
            by_cases hms1 : m=s-1
            · refine strip_hit_first_move k 4 r s m (m+5) (by omega) (by omega) ?_
              rw [show (4:Int)-1=3 by decide, candidateStrip_quotient_three k r (m+5) hk (by omega) (by omega) hrk,
                if_neg (by omega : m+5 ≠ 0), if_neg (by omega : ¬ m+5 ≤ 5)]
              omega
            · by_cases hms : m=s
              · refine strip_hit_high_coord k 4 r s m 0 hrk (by omega) (by omega) ?_
                rw [candidateStrip_quotient_four k s 0 hk (by omega) (by omega) (by omega)]
                simp [quotientFourOffset, show s≤5 by omega, hms]
              · by_cases hm5 : m≤5
                · refine strip_hit_first_move k 4 r s m m (by omega) (by omega) ?_
                  rw [show (4:Int)-1=3 by decide, candidateStrip_quotient_three k r m hk hm0 (by omega) hrk,
                    if_neg (by omega : m ≠ 0), if_pos hm5]
                  omega
                · have hmk : m < k-4 := by
                    split at hm <;> omega
                  refine strip_hit_low_coord k 4 r s m (m+4) hs (by omega) (by omega) ?_
                  rw [show (4:Int)-1=3 by decide, candidateStrip_quotient_three k (m+4) s hk hs (by omega) (by omega),
                    if_neg hz, if_pos hg.2]
                  omega
          · rw [if_neg hg] at hm
            refine strip_hit_first_move k 4 r s m (m+5) (by omega) (by omega) ?_
            rw [show (4:Int)-1=3 by decide, candidateStrip_quotient_three k r (m+5) hk (by omega) (by omega) hrk,
              if_neg (by omega : m+5 ≠ 0), if_neg (by omega : ¬ m+5 ≤ 5)]
            omega
      · rw [if_neg ht] at hm
        let t := if m=0 then 1 else m+6
        have ht' : 0 ≤ t ∧ t < s := by dsimp [t]; split <;> omega
        refine strip_hit_high_coord k 4 r s m t hrk ht'.1 ht'.2 ?_
        rw [candidateStrip_quotient_four k s t hk ht'.1 ht'.2 (by omega)]
        unfold quotientFourOffset
        dsimp [t]
        repeat' first | omega | split

theorem strip_mex_q_four (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) : StripMexAt k 4 r s := by
  obtain ⟨ha,hb⟩ := strip_no_hit_q_four k r s hk hs hrs hrk
  exact ⟨ha,hb,fun m hm0 hm => strip_witness_q_four k r s m hk hs hrs hrk hm0 hm⟩

end CastleNim.AdjacentStrip.Early
