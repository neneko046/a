import CastleNim.AdjacentStrip.Offsets
import CastleNim.AdjacentStrip.Periodic.Value
import CastleNim.Arithmetic

namespace CastleNim.AdjacentStrip.Early

def earlyOffset (k q raw p g n : Int) : Int :=
  if p = 0 then 0
  else if raw < 0 ∧ q ≤ 3 then
    stripBaseOffset g n
  else if g = 6 ∧ raw < 0 ∧ q+n ≤ 7 then
    earlyRidgeOffset k q p
  else Periodic.bandOffset p g n

private theorem stripPositiveOffset_eq_earlyOffset (k q raw p g n : Int)
    (hq : 2 ≤ q) (hp : 0 ≤ p) (hg : 2 ≤ g) (hn : 0 < n)
    (hneg : raw < 0 → q-1 ≤ p) :
    (if p=0 then 0 else stripPositiveOffset k q raw p g n) = earlyOffset k q raw p g n := by
  by_cases hz : p=0
  · simp [earlyOffset, hz]
  by_cases he : raw<0 ∧ q≤3
  · simp [earlyOffset, stripPositiveOffset, positiveStripOffset, hz, he]
  by_cases hr : g=6 ∧ raw<0 ∧ q+n≤7
  · have hp' := hneg hr.2.1
    have hbase : ¬ (n>5 ∨ (raw<0 ∧ q≤3)) := by omega
    have hpos : p≠1 := by omega
    have hridge : n≤4 ∧ min p (g-4)=2 := by omega
    simp only [earlyOffset, stripPositiveOffset, positiveStripOffset, if_neg hz, if_neg he,
      if_neg hbase, if_neg hpos, if_pos hridge, if_pos hr]
  · simp only [earlyOffset, stripPositiveOffset, if_neg hz, if_neg he, if_neg hr]
    have h := Periodic.positiveStripOffset_eq_bandOffset p g n (by omega) hg hn
    unfold positiveStripOffset at h ⊢
    simp only [he, or_false]
    exact h

theorem early_normalize (k q r s : Int) (hk : 5 ≤ k) (hq0 : 2 ≤ q) (hq1 : q ≤ 7)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (F : Int → Int → Int → Int) :
    normalizeStrip k (q-s-3) (r-s+1) F =
    (if q-s-3<0 then F (k+q-r-2) (r-s+1) (s-q+3)
     else if q<r+4 then F (q-s-3) (k+1-r+s) (r-q+4)
     else F (q-r-4) (r-s+1) (k-q+s+5)) := by
  unfold normalizeStrip
  dsimp only
  rw [emod_centered (k+2) (q-s-3) (by omega) (by omega)]
  by_cases hb : q-s-3<0
  · simp only [if_pos hb, if_neg (show ¬ q-s-3+(k+2)<r-s+1 by omega)]
    congr 1 <;> omega
  · simp only [if_neg hb]
    by_cases ha : q<r+4
    · simp only [if_pos ha, if_pos (show q-s-3<r-s+1 by omega)]
      congr 1 <;> omega
    · simp only [if_neg ha, if_neg (show ¬ q-s-3<r-s+1 by omega)]
      congr 1 <;> omega

theorem candidateStrip_eq_earlyOffset (k q r s : Int) (hk : 5 ≤ k) (hq0 : 2 ≤ q) (hq1 : q ≤ 7)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    candidateStrip k q r s =
      (if q-s-3<0 then earlyOffset k q (q-s-3) (k+q-r-2) (r-s+1) (s-q+3)
       else if q<r+4 then earlyOffset k q (q-s-3) (q-s-3) (k+1-r+s) (r-q+4)
       else earlyOffset k q (q-s-3) (q-r-4) (r-s+1) (k-q+s+5)) := by
  rw [candidateStrip_eq_normalized]
  rw [early_normalize k q r s hk hq0 hq1 hs hrs hrk
    (fun p g n => stripOffsetFromNormalized k p g (k = 4 ∧ q = 2 ∧ r = 3 ∧ s = 1)
      (stripPositiveOffset k q (q-s-3) p g n))]
  simp only [stripOffsetFromNormalized, if_neg (show ¬ k≤3 by omega), show k ≠ 4 by omega, false_and, if_false]
  split
  · exact stripPositiveOffset_eq_earlyOffset k q _ _ _ _ hq0 (by omega) (by omega) (by omega) (by omega)
  · split <;> exact stripPositiveOffset_eq_earlyOffset k q _ _ _ _ hq0 (by omega) (by omega) (by omega) (by omega)

private theorem candidateStrip_eq_base_of_negative_raw (k q r s : Int) (hk : 5 ≤ k)
    (hq0 : 2 ≤ q) (hq1 : q ≤ 3) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hraw : q-s-3 < 0) :
    candidateStrip k q r s =
      if s-q+3 ≤ 5 then s-q+3-5+max (r-s+1) 5 else s-q+3-5 := by
  rw [candidateStrip_eq_earlyOffset k q r s hk hq0 (by omega) hs hrs hrk]
  simp (disch := omega) only [earlyOffset, if_pos, if_neg, stripBaseOffset]

theorem candidateStrip_quotient_two (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    candidateStrip k 2 r s = if s ≤ 4 then max (r-3) (s+1) else s-4 := by
  rw [candidateStrip_eq_base_of_negative_raw k 2 r s hk (by omega) (by omega) hs hrs hrk (by omega)]
  by_cases h : s ≤ 4
  · simp only [if_pos h, if_pos (show s-2+3 ≤ 5 by omega)]
    omega
  · simp only [if_neg h, if_neg (show ¬ s-2+3 ≤ 5 by omega)]
    omega

theorem candidateStrip_quotient_three (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    candidateStrip k 3 r s = if s = 0 then 0 else if s ≤ 5 then max (r-4) s else s-5 := by
  by_cases hz : s = 0
  · subst s
    change candidateStrip k 3 r 0 = 0
    rw [candidateStrip_eq_earlyOffset k 3 r 0 hk (by omega) (by omega) (by omega) hrs hrk]
    simp (disch := omega) only [earlyOffset, if_pos, if_neg] <;> omega
  · rw [candidateStrip_eq_base_of_negative_raw k 3 r s hk (by omega) (by omega) hs hrs hrk (by omega), if_neg hz]
    by_cases h : s ≤ 5
    · simp only [if_pos h, if_pos (show s-3+3 ≤ 5 by omega)]
      omega
    · simp only [if_neg h, if_neg (show ¬ s-3+3 ≤ 5 by omega)]
      omega

theorem strip_offset_tail (k q r s : Int) (hk : 5 ≤ k)
    (hq0 : 2 ≤ q) (hq1 : q ≤ 7) (hs : q+3 ≤ s)
    (hrs : s < r) (hrk : r < k) : candidateStrip k q r s = s-q-2 := by
  rw [candidateStrip_eq_earlyOffset k q r s hk hq0 hq1 (by omega) hrs hrk,
    if_pos (show q-s-3<0 by omega)]
  unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
  simp (disch := omega) only [if_pos, if_neg]
  repeat' first | omega | split

private theorem earlyOffset_zero_iff (k q raw p g n : Int)
    (hk : 5 ≤ k) (hq : 2 ≤ q) (hp : 0 ≤ p) (hn : 0 < n) :
    earlyOffset k q raw p g n = 0 ↔ p = 0 := by
  unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
  repeat' first | omega | split

theorem strip_offset_zero_iff (k q r s : Int) (hk : 5 ≤ k)
    (hq0 : 2 ≤ q) (hq1 : q ≤ 7) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    candidateStrip k q r s = 0 ↔ s=q-3 ∨ r=q-4 := by
  rw [candidateStrip_eq_earlyOffset k q r s hk hq0 hq1 hs hrs hrk]
  split
  · rw [earlyOffset_zero_iff _ _ _ _ _ _ hk hq0 (by omega) (by omega)]
    omega
  · split <;> rw [earlyOffset_zero_iff _ _ _ _ _ _ hk hq0 (by omega) (by omega)] <;> omega

theorem strip_offset_positive_regular (k q r s : Int) (hk : 5 ≤ k)
    (hq0 : 4 ≤ q) (hq1 : q ≤ 7) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hb : q-2 ≤ s) (hsmall : s ≤ q+2)
    (hregular : ¬ (s ≤ q+1 ∧ r-s=5)) :
    candidateStrip k q r s = max (r-q-1) (s-q+3) := by
  rw [candidateStrip_eq_earlyOffset k q r s hk (by omega) hq1 hs hrs hrk,
    if_pos (show q-s-3<0 by omega)]
  unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
  simp (disch := omega) only [if_pos, if_neg]
  repeat' first | omega | split

end CastleNim.AdjacentStrip.Early
