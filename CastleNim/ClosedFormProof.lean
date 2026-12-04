import CastleNim.Formula
import CastleNim.ClosedForm

/-!
# Internal closed-form certificates

These arithmetic identities transfer the existing mex certificates to the
readable public specification. None is part of the challenge statement.
-/

namespace CastleNim.ClosedForm

set_option maxHeartbeats 2000000 in
private theorem sixGap_eq (k q p n : Int) (hq : 4≤q) (hp : 2≤p) (hn : 1≤n ∧ n≤4)
    (hk : p+6+n=k+2) :
    sixGap q p n = (if q-2-p<0 ∧ q+n≤7 then earlyRidgeOffset k q p
      else ridgeOffset p n (n+1)) := by
  unfold sixGap earlyRidgeOffset ridgeOffset
  repeat' first | omega | split

set_option maxHeartbeats 2000000 in
private theorem mature_eq (k q p g n : Int) (hq : 4≤q) (hp : 0≤p)
    (hg : 2≤g) (hn : 1≤n) (hk : p+g+n=k+2) :
    mature k q p g n = normalizedLayerOffset k q p g n := by
  unfold mature normalizedLayerOffset stripOffsetFromNormalized
  simp only [show ¬(k=4 ∧ q=2 ∧ p=1 ∧ g=3) by omega, ite_false]
  by_cases hsmall : k≤3
  · simp only [hsmall,ite_true]
  simp only [hsmall,ite_false]
  by_cases hp0 : p=0
  · simp only [hp0,ite_true]
  simp only [hp0,ite_false]
  by_cases hfour : k=4 ∧ g=2
  · rw [ite_eq_left hfour]
    unfold stripPositiveOffset positiveStripOffset stripBaseOffset ridgeOffset earlyRidgeOffset
    dsimp only
    repeat' first | omega | split
  rw [ite_eq_right hfour, ite_eq_right (show ¬(k=4 ∧ g=2 ∧ p≤2) by omega)]
  unfold stripPositiveOffset positiveStripOffset stripBaseOffset
  dsimp only
  simp only [show ¬(q-2-p<0 ∧ q≤3) by omega, or_false]
  by_cases hn5 : 5<n
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]
  simp only [ite_eq_right (show ¬ n>5 by omega),ite_eq_left (show n≤5 by omega)]
  by_cases hshort : p=1 ∨ g≤5
  · rw [ite_eq_left hshort]
    rcases hshort with h | h
    · subst p; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true]
    · rw [show max g 5=5 by omega]
      repeat' first | omega | split
  rw [ite_eq_right hshort,show max g 5=g by omega,ite_eq_right (show ¬ p=1 by omega)]
  by_cases hridge : n≤4 ∧ g=6
  · rw [ite_eq_left hridge,ite_eq_left (show n≤4 ∧ min p (g-4)=2 by omega)]
    obtain ⟨hn4,hg6⟩ := hridge
    subst g
    rw [show n-5+6=n+1 by omega]
    simp only [true_and]
    exact sixGap_eq k q p n hq (by omega) ⟨hn,hn4⟩ hk
  rw [ite_eq_right hridge]
  by_cases hridge2 : n≤4 ∧ p=2
  · rw [ite_eq_left hridge2,ite_eq_left (show n≤4 ∧ min p (g-4)=2 by omega),ite_eq_right (show ¬ (g=6 ∧ q-2-p<0 ∧ q+n≤7) by omega)]
    unfold ridgeOffset
    have H : p+n+n%2+(if p≤4 ∧ n≤2 then 2 else 0)=6 := by split <;> omega
    rw [H]; congr 1 <;> omega
  · rw [ite_eq_right hridge2,ite_eq_right (show ¬ (n≤4 ∧ min p (g-4)=2) by omega)]; omega

set_option maxHeartbeats 2000000 in
private theorem opening_eq (k q r s : Int) (hq : 2≤q) (hq' : q≤3)
    (hs : 0≤s) (hrs : s<r) (hr : r<k) : opening k q r s = stripOffset k q r s := by
  rw [stripOffset_eq_normalized]
  unfold normalizeStrip
  dsimp only
  by_cases ht : q-s-3<0
  · rw [emod_negative (k+2) (q-s-3) (by omega) ht]
    rw [ite_eq_right (show ¬ q-s-3+(k+2)<r-s+1 by omega)]
    unfold opening stripOffsetFromNormalized stripPositiveOffset positiveStripOffset stripBaseOffset
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    repeat' first | omega | split
  · have hq3 : q=3 := by omega
    have hs0 : s=0 := by omega
    subst q; subst s
    rw [show (3:Int)-0-3=0 by omega,Int.zero_emod,ite_eq_left (show 0<r-0+1 by omega)]
    unfold opening stripOffsetFromNormalized
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true]
    repeat' first | omega | split

private theorem strip_eq (k q r s : Int) (hq : 2≤q) (hs : 0≤s)
    (hrs : s<r) (hr : r<k) : strip k q r s = stripOffset k q r s := by
  unfold strip
  by_cases h : q≤3
  · rw [ite_eq_left h]; exact opening_eq k q r s hq h hs hrs hr
  rw [ite_eq_right h, stripOffset_eq_normalizedLayer k q r s hq hs hrs hr]
  unfold normalizeStrip
  dsimp only
  let L := k+2
  let raw := q-s-3
  let d := r-s+1
  let z := raw%L
  have hz0 : 0≤z := Int.emod_nonneg raw (show L≠0 by dsimp [L]; omega)
  have hzU : z<L := Int.emod_lt_of_pos raw (show 0<L by dsimp [L]; omega)
  have hd : 2≤d ∧ d≤L-2 := by dsimp [L,d]; omega
  have hmod : (raw-d)%L = (z-d)%L := (Int.emod_sub_emod raw L d).symm
  rw [show q-r-4=raw-d by dsimp [raw,d]; omega]
  change mature k q (min z ((raw-d)%L)) (max z ((raw-d)%L)-min z ((raw-d)%L)) (L-max z ((raw-d)%L)) =
    normalizedLayerOffset k q (if z<d then z else z-d) (if z<d then L-d else d)
      (L-(if z<d then z else z-d)-(if z<d then L-d else d))
  rw [hmod, emod_centered L (z-d) (by omega) (by omega)]
  by_cases hz : z<d
  · simp only [ite_eq_left hz,ite_eq_left (show z-d<0 by omega)]
    rw [show min z (z-d+L)=z by omega,show max z (z-d+L)=z-d+L by omega]
    rw [mature_eq k q _ _ _ (by omega) (by omega) (by omega) (by omega) (by dsimp [L] at *; omega)]
    congr 1 <;> omega
  · simp only [ite_eq_right hz,ite_eq_right (show ¬ z-d<0 by omega)]
    rw [show min z (z-d)=z-d by omega,show max z (z-d)=z by omega]
    rw [mature_eq k q _ _ _ (by omega) (by omega) (by omega) (by omega) (by dsimp [L] at *; omega)]
    congr 1 <;> omega

private theorem quotientOne_eq (k v r s : Int) :
    quotientOne k v r s = quotientOneValue k v r s := by
  unfold quotientOne quotientOneValue
  repeat' first | omega | split

private theorem block_eq (k u v r s : Int) (hu : 0≤u) (hs : 0≤s) (hr : r<k) :
    block k u v r s = orderedBlockValue k u v r s := by
  unfold block orderedBlockValue adjacentStripValue quotientParity
  by_cases h1 : u=1
  · simp only [h1,ite_true,quotientOne_eq]
  simp only [h1,ite_false]
  by_cases h : v=u+1 ∧ r>s
  · simp only [ite_eq_left h]
    by_cases h0 : u=0
    · simp only [ite_eq_left h0]
    · simp only [ite_eq_right h0]
      congr 1
      exact strip_eq k u r s (by omega) hs h.2 hr
  · simp only [ite_eq_right h]

theorem infinite_eq (k a b : Nat) (hk : 0<k) :
    infiniteFormula k a b = infiniteGrundyFormula k a b := by
  unfold infiniteFormula infiniteGrundyFormula infiniteGrundyFormulaInt
  dsimp only
  congr 1
  exact block_eq _ _ _ _ _ (Int.ediv_nonneg (by omega) (by omega))
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))

private theorem boundary_sorted (k c a b : Int) (hk : 0<k) (hab : a≤b) :
    Finite.boundaryValueInt k c a b =
      if a/k=2 ∧ b/k=3 then Finite.boundaryStripValue c (a%k) (b%k)
      else infiniteGrundyFormulaInt k a b := by
  unfold Finite.boundaryValueInt
  have hd := Int.ediv_le_ediv hk hab
  by_cases h : a/k=2 ∧ b/k=3
  · simp only [ite_eq_left h]
  · simp only [h,ite_false, show ¬ (a/k=3 ∧ b/k=2) by omega]

theorem finite_eq (k N a b : Nat) (hk : 0<k) :
    finiteFormula k N a b = finiteGrundyFormula k N a b := by
  have sorted (a b : Nat) (hab : a≤b) : finiteFormula k N a b = finiteGrundyFormula k N a b := by
    unfold finiteFormula finiteGrundyFormula
    simp only [Int.min_eq_left (show (a:Int)≤b by omega), Int.max_eq_right (show (a:Int)≤b by omega)]
    have hf := infinite_eq k a b hk
    by_cases h1 : 2≤k ∧ N=3*k+1
    · rw [ite_eq_left h1]
      have he : ((2≤k ∧ N=3*k+1) ∨ (4≤k ∧ N=3*k+2)) ↔ True := iff_true_intro (Or.inl h1)
      simp only [he,true_and,Finite.boundaryValue]
      rw [boundary_sorted _ _ _ _ (by omega) (by omega)]
      unfold Finite.boundaryStripValue
      have hc : (N:Int)-3*k-1=0 := by omega
      rw [hc]
      by_cases h : (a:Int)/k=2 ∧ (b:Int)/k=3
      · simp only [ite_eq_left h]; rfl
      · simp only [ite_eq_right h]; exact hf
    · by_cases h2 : 4≤k ∧ N=3*k+2
      · rw [ite_eq_right h1,ite_eq_left h2]
        have he : ((2≤k ∧ N=3*k+1) ∨ (4≤k ∧ N=3*k+2)) ↔ True := iff_true_intro (Or.inr h2)
        simp only [he,true_and,Finite.boundaryValue]
        rw [boundary_sorted _ _ _ _ (by omega) (by omega)]
        unfold Finite.boundaryStripValue
        have hc : (N:Int)-3*k-1=1 := by omega
        rw [hc]
        by_cases h : (a:Int)/k=2 ∧ (b:Int)/k=3
        · simp only [ite_eq_left h]; rfl
        · simp only [ite_eq_right h]; exact hf
      · simp only [h1,h2,false_or,false_and,ite_false,hf]
  by_cases hab : a≤b
  · exact sorted a b hab
  · rw [finiteGrundyFormula_comm k N a b]
    have hswap : finiteFormula k N a b = finiteFormula k N b a := by
      unfold finiteFormula infiniteFormula
      rw [Int.min_comm (a:Int) b,Int.max_comm (a:Int) b]
    rw [hswap]
    exact sorted b a (by omega)

end CastleNim.ClosedForm
