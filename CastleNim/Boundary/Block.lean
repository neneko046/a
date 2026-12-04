import CastleNim.Boundary.Strip
import CastleNim.Block.NonStrip
import CastleNim.Strip.Initial

namespace CastleNim.Finite
open Block

def boundaryBlockValue (k c u v r s : Int) : Int :=
  if u=2 ∧ v=3 then boundaryStripValue c r s
  else if u=3 ∧ v=2 then boundaryStripValue c s r
  else blockValue k u v r s

def InsideBoundary (k c u r : Int) : Prop :=
  0≤u ∧ 0≤r ∧ r<k ∧ (u<3 ∨ u=3 ∧ r≤c)

def IsBoundaryBlockMove (k c u v r s w z t h : Int) : Prop :=
  InsideBoundary k c w t ∧ InsideBoundary k c z h ∧
  ((w=u-1 ∧ t=r ∧ IsBlockShift v s z h) ∨ (z=v-1 ∧ h=s ∧ IsBlockShift u r w t))

def HitsBlockValue (k c u v r s m : Int) : Prop :=
  ∃ w z t h : Int, IsBoundaryBlockMove k c u v r s w z t h ∧ boundaryBlockValue k c w z t h=m

theorem hitsBlockValue_iff_hitsStripValue (k c r s m : Int) (hk : 2≤k) (hc : 0≤c ∧ c≤1)
    (hs : 0≤s ∧ s≤c) (hr : s<r ∧ r<k) :
    HitsBlockValue k c 2 3 r s m ↔ HitsStripValue k c r s m := by
  constructor
  · rintro ⟨w,z,t,h,⟨hw,hz,hm⟩,hv⟩
    unfold IsBlockShift at hm
    rcases hm with ⟨hw1,ht,⟨hz2,hsh⟩ | hz3 | ⟨hz4,hhs⟩⟩ | ⟨hz2,hh,⟨hw1,hrt⟩ | hw2 | ⟨hw3,htr⟩⟩
    · have hw1' : w=1 := by omega
      have hz2' : z=2 := by omega
      subst w; subst z; subst t
      left; exact ⟨h,hsh,hz.2.2.1,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using hv⟩
    · have hw1' : w=1 := by omega
      subst w; subst z; subst t
      right; left; exact ⟨h,hz.2.1,by unfold InsideBoundary at hz; omega,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using hv⟩
    · unfold InsideBoundary at hz; omega
    · have hw1' : w=1 := by omega
      have hz2' : z=2 := by omega
      subst w; subst z; subst h
      right; right; left; exact ⟨t,hrt,hw.2.2.1,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using hv⟩
    · have hz2' : z=2 := by omega
      subst w; subst z; subst h
      right; right; right; left
      simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity] using hv.symm
    · have hz2' : z=2 := by omega
      have hw3' : w=3 := by omega
      subst w; subst z; subst h
      right; right; right; right
      exact ⟨t,hw.2.1,by unfold InsideBoundary at hw; omega,htr,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using hv⟩
  · intro h
    unfold HitsStripValue at h
    rcases h with ⟨a,ha,hak,he⟩ | ⟨a,ha,hac,he⟩ | ⟨a,ha,hak,he⟩ | he | ⟨a,ha,hac,har,he⟩
    · refine ⟨1,2,r,a,?_,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using he⟩
      unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega
    · refine ⟨1,3,r,a,?_,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using he⟩
      unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega
    · refine ⟨1,2,a,s,?_,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using he⟩
      unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega
    · refine ⟨2,2,0,s,?_,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using he.symm⟩
      unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega
    · refine ⟨3,2,a,s,?_,by simpa [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, boundaryStripValue] using he⟩
      unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega


-- The finite target restriction is exactly the original block move with a cap.
theorem isBoundaryBlockMove_iff (k c u v r s w z t h : Int) :
    IsBoundaryBlockMove k c u v r s w z t h ↔ IsBlockMove k u v r s w z t h ∧
      LexLE w t 3 c ∧ LexLE z h 3 c := by
  unfold IsBoundaryBlockMove InsideBoundary IsBlockMove LexLE
  constructor
  · rintro ⟨⟨hw,ht,htk,hc1⟩,⟨hz,hh,hhk,hc2⟩,hm⟩
    exact ⟨⟨hw,hz,⟨ht,htk⟩,⟨hh,hhk⟩,hm⟩,hc1,hc2⟩
  · rintro ⟨⟨hw,hz,⟨ht,htk⟩,⟨hh,hhk⟩,hm⟩,hc1,hc2⟩
    exact ⟨⟨hw,ht,htk,hc1⟩,⟨hz,hh,hhk,hc2⟩,hm⟩

-- At any ordered nonstrip source, the corrected source value is unchanged.
theorem boundaryBlockValue_eq_blockValue_of_not_mem_strip (k c u v r s : Int) (ho : u≤v)
    (hn : ¬(u=2 ∧ v=3 ∧ s<r)) : boundaryBlockValue k c u v r s = blockValue k u v r s := by
  unfold boundaryBlockValue
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp [boundaryStripValue, blockValue, orderedBlockValue, quotientParity, show ¬ s<r by omega, show r≤s by omega]
  · rw [ite_eq_right (by omega)]

-- A corrected strip target can only be reached from a source of small value.
private theorem nonstrip_source_value_le_two (k u v r s : Int)
    (hsrc : (u=2 ∧ v=3 ∧ r≤s) ∨ (u=3 ∧ v=3)) :
    blockValue k u v r s ≤ 2 := by
  rcases hsrc with ⟨rfl,rfl,hrs⟩ | ⟨rfl,rfl⟩
  · simp [blockValue, orderedBlockValue, quotientParity, show ¬ s<r by omega]
  · simp [blockValue, orderedBlockValue, quotientParity]

-- Both value functions exceed two on an accessible corrected strip target.
private theorem strip_target_values_gt_two (k c r s : Int)
    (hk : 2≤k) (hc : 0≤c ∧ c≤1)
    (hr : 0≤r ∧ r<k) (hs : 0≤s ∧ s≤c ∧ s<r) :
    2 < blockValue k 2 3 r s ∧ 2 < boundaryStripValue c r s := by
  rw [Strip.Initial.block_value k r s hk hr.2 (by omega)]
  simp [boundaryStripValue, show ¬ r≤s by omega, Strip.Initial.smallKValue,
    Strip.Initial.value, hs.2.2, show s≤4 by omega, Int.max_def]
  repeat' first | omega | split

-- Any change accessible from a nonstrip source is above its mex.
theorem blockValue_le_two_of_boundaryBlockValue_ne (k c u v r s w z t h : Int)
    (hk : 2≤k) (hc : 0≤c ∧ c≤1) (hu : InsideBoundary k c u r) (hv : InsideBoundary k c v s)
    (ho : u≤v) (hn : ¬(u=2 ∧ v=3 ∧ s<r))
    (hm : IsBoundaryBlockMove k c u v r s w z t h)
    (hd : blockValue k w z t h ≠ boundaryBlockValue k c w z t h) :
    blockValue k u v r s≤2 ∧ 2<blockValue k w z t h ∧ 2<boundaryBlockValue k c w z t h := by
  have hstrip : (w=2 ∧ z=3 ∧ h<t) ∨ (w=3 ∧ z=2 ∧ t<h) := by
    unfold boundaryBlockValue at hd
    split at hd
    · rename_i h23
      obtain ⟨rfl,rfl⟩ := h23
      left; refine ⟨rfl,rfl,?_⟩
      by_cases hlt : h<t
      · exact hlt
      · exact False.elim (hd (by simp [blockValue, orderedBlockValue, quotientParity, boundaryStripValue, hlt, show t≤h by omega]))
    · split at hd
      · rename_i h32
        obtain ⟨rfl,rfl⟩ := h32
        right; refine ⟨rfl,rfl,?_⟩
        by_cases hlt : t<h
        · exact hlt
        · exact False.elim (hd (by simp [blockValue, orderedBlockValue, quotientParity, boundaryStripValue, hlt, show h≤t by omega]))
      · exact False.elim (hd rfl)
  rcases hstrip with ⟨rfl,rfl,hlt⟩ | ⟨rfl,rfl,hlt⟩
  · have hsrc : (u=2 ∧ v=3 ∧ r≤s) ∨ (u=3 ∧ v=3) := by
      unfold IsBoundaryBlockMove InsideBoundary IsBlockShift at hm
      unfold InsideBoundary at hu hv
      omega
    have hh := hm.2.1
    have hhc : h≤c := by unfold InsideBoundary at hh; omega
    have hvals := strip_target_values_gt_two k c t h hk hc
      ⟨hm.1.2.1, hm.1.2.2.1⟩ ⟨hm.2.1.2.1, hhc, hlt⟩
    exact ⟨nonstrip_source_value_le_two k u v r s hsrc, hvals.1,
      by simpa [boundaryBlockValue] using hvals.2⟩
  · have hsrc : (u=2 ∧ v=3 ∧ r≤s) ∨ (u=3 ∧ v=3) := by
      unfold IsBoundaryBlockMove InsideBoundary IsBlockShift at hm
      unfold InsideBoundary at hu hv
      omega
    have ht := hm.1
    have htc : t≤c := by unfold InsideBoundary at ht; omega
    have hvals := strip_target_values_gt_two k c h t hk hc
      ⟨hm.2.1.2.1, hm.2.1.2.2.1⟩ ⟨hm.1.2.1, htc, hlt⟩
    refine ⟨nonstrip_source_value_le_two k u v r s hsrc, ?_, ?_⟩
    · have he : blockValue k 3 2 t h = blockValue k 2 3 h t := by simp [blockValue]
      rw [he]
      exact hvals.1
    · simpa [boundaryBlockValue] using hvals.2

-- No separate nonstrip hypothesis: use the original source-height theorem.
theorem isMex_boundaryBlockValue (k c u v r s : Int) (hk : 2≤k) (hc : 0≤c ∧ c≤1)
    (hcase : c=0 ∨ 4≤k) (hu : InsideBoundary k c u r) (hv : InsideBoundary k c v s)
    (ho : u≤v) (hsort : u<v ∨ r≤s) :
    ¬HitsBlockValue k c u v r s (boundaryBlockValue k c u v r s) ∧
    ∀ m : Int, 0≤m → m<boundaryBlockValue k c u v r s → HitsBlockValue k c u v r s m := by
  by_cases hstrip : u=2 ∧ v=3 ∧ s<r
  · obtain ⟨rfl,rfl,hrs⟩ := hstrip
    have hs : 0≤s ∧ s≤c := by unfold InsideBoundary at hv; omega
    have hr : s<r ∧ r<k := ⟨hrs,hu.2.2.1⟩
    obtain ⟨hno,hw⟩ := boundaryStripValue_mex k c r s hk hc hcase hs hr
    have he : boundaryBlockValue k c 2 3 r s = boundaryStripValue c r s := by simp [boundaryBlockValue]
    rw [he,hitsBlockValue_iff_hitsStripValue k c r s _ hk hc hs hr]
    exact ⟨hno,fun m hm0 hm => (hitsBlockValue_iff_hitsStripValue k c r s m hk hc hs hr).2 (hw m hm0 hm)⟩
  · rw [boundaryBlockValue_eq_blockValue_of_not_mem_strip k c u v r s ho hstrip]
    have hn : ¬(2≤u ∧ v=u+1 ∧ s<r) := by unfold InsideBoundary at hu hv; omega
    obtain ⟨hno,hw⟩ := Block.NonStrip.mex_at_source_height k u v r s (by omega) hu.1 ho hsort
      ⟨hu.2.1,hu.2.2.1⟩ ⟨hv.2.1,hv.2.2.1⟩ hn
    constructor
    · rintro ⟨w,z,t,h,hm,he⟩
      by_cases hd : blockValue k w z t h = boundaryBlockValue k c w z t h
      · exact hno w z t h ((isBoundaryBlockMove_iff k c u v r s w z t h).1 hm).1 (hd.trans he)
      · have hb := blockValue_le_two_of_boundaryBlockValue_ne k c u v r s w z t h hk hc hu hv ho hstrip hm hd
        omega
    · intro m hm0 hm
      obtain ⟨w,z,t,h,hmv,hw,hz,he⟩ := hw m hm0 hm
      have hcap : LexLE v s 3 c := hv.2.2.2
      have hmove := (isBoundaryBlockMove_iff k c u v r s w z t h).2
        ⟨hmv, hw.trans hcap, hz.trans hcap⟩
      refine ⟨w,z,t,h,hmove,?_⟩
      by_cases hd : blockValue k w z t h = boundaryBlockValue k c w z t h
      · omega
      · have hb := blockValue_le_two_of_boundaryBlockValue_ne k c u v r s w z t h hk hc hu hv ho hstrip hmove hd
        omega

end CastleNim.Finite
