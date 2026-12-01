import CastleNim.AdjacentStrip.Offsets
import CastleNim.AdjacentStrip.Periodic.Coordinates

namespace CastleNim.AdjacentStrip

theorem normalized_representative_eq_offset (k raw h : Int)
    (hk : 0 < k) (hhlo : 2 ≤ h) (hhhi : h ≤ k) :
    normalizeStrip k raw h (fun p g _ => Periodic.representativeOffset k p (p+g)) =
      Periodic.offset k raw (raw-h) := by
  let L := k+2
  let z := raw%L
  have hL : 0 < L := by dsimp [L]; omega
  have hz0 : 0 ≤ z := Int.emod_nonneg raw (by omega)
  have hzU : z < L := Int.emod_lt_of_pos raw hL
  have hmod : (raw-h)%L = (z-h)%L := by
    exact (Int.emod_sub_emod raw L h).symm
  change Periodic.representativeOffset k (if z < h then z else z-h)
     ((if z < h then z else z-h)+(if z < h then L-h else h)) =
     Periodic.representativeOffset k (min z ((raw-h)%L)) (max z ((raw-h)%L))
  rw [hmod, emod_centered L (z-h) (by omega) (by omega)]
  by_cases hz : z < h
  · simp only [ite_eq_left hz, ite_eq_left (show z-h<0 by omega)]
    congr 1 <;> omega
  · simp only [ite_eq_right hz, ite_eq_right (show ¬ z-h<0 by omega)]
    congr 1 <;> omega

def StripCorrectionsExcluded (k q r s : Int) : Prop :=
  ¬ (k = 4 ∧ q = 2 ∧ r = 3 ∧ s = 1) ∧
  ¬ (q-s-3 < 0 ∧ q ≤ 3) ∧
  ¬ (r-s = 5 ∧ q-s-3 < 0 ∧ s ≤ 4)

theorem strip_corrections_excluded_of_seven_le (k q r s : Int) (hq : 7 ≤ q) :
    StripCorrectionsExcluded k q r s := by
  unfold StripCorrectionsExcluded
  omega

def PeriodicFormulaApplies (k q r s : Int) : Prop :=
  StripCorrectionsExcluded k q r s ∨ (k ≤ 4 ∧ ¬ (k=4 ∧ q=2 ∧ r=3 ∧ s=1))

theorem candidateStrip_eq_periodicOffset (k q r s : Int)
    (hk : 0 < k) (hq : 2 ≤ q) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hc : PeriodicFormulaApplies k q r s) :
    candidateStrip k q r s = Periodic.offset k (q-s-3) (q-r-4) := by
  rw [show q-r-4=q-s-3-(r-s+1) by omega,
    ← normalized_representative_eq_offset k _ _ hk (by omega) (by omega)]
  let L := k+2
  let raw := q-s-3
  let h := r-s+1
  let z := raw%L
  let p := if z<h then z else z-h
  let g := if z<h then L-h else h
  let n := L-p-g
  have hz0 : 0 ≤ z := Int.emod_nonneg raw (by dsimp [L]; omega)
  have hz1 : z < L := Int.emod_lt_of_pos raw (by dsimp [L]; omega)
  have hg : 2 ≤ g ∧ g ≤ k := by dsimp [g,L,h]; split <;> omega
  have hn : n ≤ k := by
    by_cases hz : z<h <;> simp only [n,p,g,hz,ite_true,ite_false,L] <;> dsimp [h] <;> omega
  have hnot : ¬ (k=4 ∧ q=2 ∧ r=3 ∧ s=1) := hc.elim And.left And.right
  have hspecial : ¬ (g=6 ∧ raw<0 ∧ q+n≤7) := by
    rintro ⟨hg6, hraw, hqn⟩
    rcases hc with hc | ⟨hk4,_⟩
    · have hw : z = raw+L := emod_negative L raw (by dsimp [raw,L]; omega) hraw
      have hz : ¬ z<h := by dsimp [raw,L,h] at hw ⊢; omega
      have hg' : g=h := ite_eq_right hz
      have hn' : n=s-q+3 := by
        dsimp [n,p,g]
        rw [ite_eq_right hz,ite_eq_right hz,hw]
        dsimp [raw,L,h]
        omega
      apply hc.2.2
      dsimp [raw,h] at hg' hraw
      omega
    · omega
  change stripOffsetFromNormalized k p g (k=4 ∧ q=2 ∧ r=3 ∧ s=1)
    (stripPositiveOffset k q raw p g n) = Periodic.representativeOffset k p (p+g)
  have hgap : p+g-p=g := by omega
  have hnn : k+2-(p+g)=n := by dsimp [n,L]; omega
  have hp0 : 0 ≤ p := by dsimp [p]; split <;> omega
  have hn0 : 0 < n := by
    by_cases hz : z<h <;> simp only [n,p,g,hz,ite_true,ite_false,L] <;> omega
  by_cases hp : p=0
  · simp [stripOffsetFromNormalized, Periodic.representativeOffset, hnot, hp]
  · have he : stripPositiveOffset k q raw p g n = Periodic.bandOffset p g n := by
      unfold stripPositiveOffset
      simp only [hspecial, ite_false]
      rcases hc with hc | ⟨hk4,_⟩
      · have he : ¬ (raw<0 ∧ q≤3) := hc.2.1
        have h := Periodic.positiveStripOffset_eq_bandOffset p g n (by omega) hg.1 hn0
        unfold positiveStripOffset at h ⊢
        simp only [he, or_false]
        exact h
      · have hb : (if n≤5 then n-5+max g 5 else n-5)=n := by
          rw [ite_eq_left (by omega),show max g 5=5 by omega]
          omega
        have hr : ¬ (n≤4 ∧ min p (g-4)=2) := by omega
        simp [positiveStripOffset, Periodic.bandOffset, hb, hr, hp,
          show ¬ n>5 by omega, show g≤5 by omega, stripBaseOffset]
    simp [stripOffsetFromNormalized, Periodic.representativeOffset, hgap, hnn, hnot, hp, he]

theorem strip_mex_of_periodic_successors (k q r s : Int)
    (hq : 3 ≤ q) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hc : candidateStrip k q r s = Periodic.offset k (q-s-3) (q-r-4))
    (hcmp : ∀ Q R S : Int, 2 ≤ Q → 0 ≤ S → S < R → R < k →
      ((Q=q-1 ∧ r=R ∧ s≤S) ∨ (Q=q-1 ∧ s=S ∧ r≤R) ∨ (Q=q ∧ s=R)) →
      (candidateStrip k Q R S = Periodic.offset k (Q-S-3) (Q-R-4) ∨
       (candidateStrip k q r s < candidateStrip k Q R S ∧
        candidateStrip k q r s < Periodic.offset k (Q-S-3) (Q-R-4))))
    (hm : Periodic.MexAt (Periodic.offset k) k (q-s-3) (r-s+1)) : StripMexAt k q r s := by
  have ha : ∀ j, 2 ≤ j → j ≤ r-s+1 → ∀ m, m ≤ candidateStrip k q r s →
      (firstSuccessorOffset k q r j = m ↔ Periodic.offset k (q-r-5) (q-r-5+j) = m) := by
    intro j hj0 hj1 m hm'
    unfold firstSuccessorOffset
    have h := hcmp (q-1) r (r+1-j) (by omega) (by omega) (by omega) hrk
      (Or.inl ⟨rfl,rfl,by omega⟩)
    rw [show q-1-(r+1-j)-3=q-r-5+j by omega,show q-1-r-4=q-r-5 by omega,
      Periodic.offset_comm k (q-r-5+j) (q-r-5)] at h
    rcases h with he | he <;> omega
  have hb : ∀ j, r-s+1 ≤ j → j ≤ k → ∀ m, m ≤ candidateStrip k q r s →
      (secondSuccessorOffset k q s j = m ↔ Periodic.offset k (q-s-4) (q-s-4-j) = m) := by
    intro j hj0 hj1 m hm'
    unfold secondSuccessorOffset
    by_cases hb : j≤k-s
    · rw [ite_eq_left hb]
      have h := hcmp (q-1) (s+j-1) s (by omega) hs (by omega) (by omega)
        (Or.inr (Or.inl ⟨rfl,rfl,by omega⟩))
      rw [show q-1-s-3=q-s-4 by omega, show q-1-(s+j-1)-4=q-s-4-j by omega] at h
      rcases h with he | he <;> omega
    · rw [ite_eq_right hb]
      have h := hcmp q s (s+j-1-k) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (Or.inr ⟨rfl,rfl⟩))
      rw [show q-(s+j-1-k)-3=(q-s-4-j)+(k+2) by omega,
        Periodic.offset_comm k ((q-s-4-j)+(k+2)) (q-s-4),
        Periodic.offset_add_period_right] at h
      rcases h with he | he <;> omega
  simp only [Periodic.MexAt, OffsetMex, HitsOffset] at hm
  rw [show q-s-3-(r-s+1)=q-r-4 by omega, ← hc,
    show q-s-3-1=q-s-4 by omega, show q-r-4-1=q-r-5 by omega] at hm
  refine ⟨?_,?_,?_⟩
  · intro j h0 h1 he
    exact hm.1 j h0 h1 ((ha j h0 h1 _ (by omega)).mp he)
  · intro j h0 h1 he
    exact hm.2.1 j h0 h1 ((hb j h0 h1 _ (by omega)).mp he)
  · intro m h0 h1
    rcases hm.2.2 m h0 h1 with ⟨j,hj0,hj1,hv⟩ | ⟨j,hj0,hj1,hv⟩
    · exact Or.inl ⟨j,hj0,hj1,(ha j hj0 hj1 m (by omega)).mpr hv⟩
    · exact Or.inr ⟨j,hj0,hj1,(hb j hj0 hj1 m (by omega)).mpr hv⟩

end CastleNim.AdjacentStrip
