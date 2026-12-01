import CastleNim.AdjacentStrip.Early.Value
import CastleNim.AdjacentStrip.PeriodicTransfer

namespace CastleNim.AdjacentStrip.Early

theorem periodic_band (k q r s : Int) (hk : 5≤k) (hq : 4≤q) (hq7 : q≤7)
    (hs : 0≤s) (hrs : s<r) (hrk : r<k) :
    Periodic.offset k (q-s-3) (q-r-4) =
      if q-s-3<0 then Periodic.bandOffset (k+q-r-2) (r-s+1) (s-q+3)
      else if q<r+4 then Periodic.bandOffset (q-s-3) (k+1-r+s) (r-q+4)
      else Periodic.bandOffset (q-r-4) (r-s+1) (k-q+s+5) := by
  have hnorm := (normalized_representative_eq_offset k (q-s-3) (r-s+1) (by omega) (by omega) (by omega)).symm
  rw [show q-s-3-(r-s+1)=q-r-4 by omega] at hnorm
  rw [hnorm]
  have h := early_normalize k q r s hk (by omega) hq7 hs hrs hrk
    (fun p g _ => Periodic.representativeOffset k p (p+g))
  rw [h]
  have he (p g n : Int) (heq : n=k+2-p-g) :
      Periodic.representativeOffset k p (p+g) = Periodic.bandOffset p g n := by
    rw [Periodic.representativeOffset_eq_bandOffset k p (p+g) hk]
    congr 1 <;> omega
  by_cases hb : q-s-3<0
  · simp only [ite_eq_left hb]
    exact he (k+q-r-2) (r-s+1) (s-q+3) (by omega)
  · simp only [ite_eq_right hb]
    by_cases ha : q<r+4
    · simp only [ite_eq_left ha]
      exact he (q-s-3) (k+1-r+s) (r-q+4) (by omega)
    · simp only [ite_eq_right ha]
      exact he (q-r-4) (r-s+1) (k-q+s+5) (by omega)

theorem ridge_offset_eqs (k q s : Int) (hk : 5 ≤ k) (hq : 4 ≤ q)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (hb : q-s-3 < 0) (hrk : s+5 < k) :
    candidateStrip k q (s+5) s = (if q≤5 then max (q+2) (k-4+q%2)
                             else k-4+(if k+q-s-7=5 then 2 else 0)) ∧
    Periodic.offset k (q-s-3) (q-(s+5)-4) =
      k-4+(s-q+3)%2+(if k+q-s-7≤4 ∧ s-q+3≤2 then 2 else 0) := by
  constructor
  · rw [candidateStrip_eq_earlyOffset k q (s+5) s hk (by omega) (by omega) hs (by omega) hrk,
      ite_eq_left hb]
    unfold earlyOffset Periodic.bandOffset stripBaseOffset earlyRidgeOffset
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> repeat' first | omega | split
  · rw [periodic_band k q (s+5) s hk hq (by omega) hs (by omega) hrk, ite_eq_left hb]
    unfold Periodic.bandOffset
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    repeat' first | omega | split

theorem ridge_successor_eq_or_gt (k q r s Q S : Int)
    (hk : 5≤k) (hq : 5≤q) (hq7 : q≤7) (hs : 0≤s) (hrs : s<r) (hrk : r<k)
    (hc : StripCorrectionsExcluded k q r s)
    (hQ : 4≤Q) (hS : 0≤S) (hS4 : S≤4) (hneg : Q-S-3<0) (hR : S+5<k)
    (hmove : (Q=q-1 ∧ r=S+5 ∧ s≤S) ∨
      (Q=q-1 ∧ s=S ∧ r≤S+5) ∨ (Q=q ∧ s=S+5)) :
    candidateStrip k Q (S+5) S = Periodic.offset k (Q-S-3) (Q-(S+5)-4) ∨
    (candidateStrip k q r s < candidateStrip k Q (S+5) S ∧
     candidateStrip k q r s < Periodic.offset k (Q-S-3) (Q-(S+5)-4)) := by
  obtain ⟨hv,hp⟩ := ridge_offset_eqs k Q S hk hQ hS hS4 hneg hR
  rw [hv,hp,candidateStrip_eq_periodicOffset k q r s (by omega) (by omega) hs hrs hrk (Or.inl hc),
      periodic_band k q r s hk (by omega) hq7 hs hrs hrk]
  have hnot := hc.2.2
  rcases hmove with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
  all_goals
    unfold Periodic.bandOffset
    try simp (disch := omega) only [ite_eq_left,ite_eq_right]
    repeat' first | omega | split

theorem strip_mex_of_corrections_excluded (k q r s : Int)
    (hk : 5≤k) (hq : 5≤q) (hq7 : q≤7) (hs : 0≤s) (hrs : s<r) (hrk : r<k)
    (hc : StripCorrectionsExcluded k q r s)
    (hm : Periodic.MexAt (Periodic.offset k) k (q-s-3) (r-s+1)) : StripMexAt k q r s := by
  apply strip_mex_of_periodic_successors k q r s (by omega) hs hrs hrk
    (candidateStrip_eq_periodicOffset k q r s (by omega) (by omega) hs hrs hrk (Or.inl hc)) _ hm
  intro Q R S _ hS hSR hRk hmv
  have hQ : 4 ≤ Q := by rcases hmv with h | h | h <;> omega
  by_cases h : StripCorrectionsExcluded k Q R S
  · exact Or.inl (candidateStrip_eq_periodicOffset k Q R S (by omega) (by omega) hS hSR hRk (Or.inl h))
  · unfold StripCorrectionsExcluded at h
    have hR : R=S+5 := by omega
    subst R
    exact ridge_successor_eq_or_gt k q r s Q S hk hq hq7 hs hrs hrk hc hQ hS (by omega) (by omega) hRk hmv

end CastleNim.AdjacentStrip.Early
