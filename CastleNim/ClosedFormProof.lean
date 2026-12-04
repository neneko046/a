import CastleNim.Formula
import CastleNim.ClosedForm

/-!
# Internal closed-form certificates

These arithmetic identities transfer the existing mex certificates to the
readable public specification. None is part of the challenge statement.
-/

namespace CastleNim.ClosedForm

-- For later layers the only time-dependent long-gap ridge is gap six.
private def sixRidge (q p n : Int) : Int :=
  let S := p+n
  if q≤p+1 ∧ q+n≤7 then
    if q=6 then S + (if p=5 then 2 else 0)
    else max (q+2) (S+q%2)
  else S+n%2+(if p≤4 ∧ n≤2 then 2 else 0)

-- A chart of the mature bands, with the transition in layer three explicit.
private def laterLabel (k q p g n : Int) : Int :=
  if k≤3 then
    if p=0 then 1 else if k=3 ∧ p=1 ∧ g=2 then 2 else 0
  else if p=0 then 0
  else if k=4 ∧ g=2 ∧ p≤2 then p+1
  else if 5<n then n-5
  else if p=1 ∨ g≤5 then n
  else
    let base := n+g-5
    if q=3 ∨ n=5 then base
    else if g=6 then sixRidge q p n
    else if p=2 then max base 6
    else base

private theorem sixRidge_eq (k q p n : Int) (_hq : 4≤q) (hp : 2≤p) (hn : 1≤n ∧ n≤4)
    (hk : p+6+n=k+2) :
    sixRidge q p n = (if (6:Int)=6 ∧ q-2-p<0 ∧ q+n≤7 then earlyRidgeOffset k q p
      else ridgeOffset p n (n+1)) := by
  unfold sixRidge
  dsimp only
  by_cases ht : q≤p+1 ∧ q+n≤7
  · rw [ite_eq_left ht, ite_eq_left (show (6:Int)=6 ∧ q-2-p<0 ∧ q+n≤7 by omega)]
    unfold earlyRidgeOffset
    by_cases h6 : q=6
    · rw [ite_eq_left h6, ite_eq_right (show ¬ q≤5 by omega)]; omega
    · rw [ite_eq_right h6, ite_eq_left (show q≤5 by omega)]; congr 1 <;> omega
  · rw [ite_eq_right ht, ite_eq_right (show ¬ ((6:Int)=6 ∧ q-2-p<0 ∧ q+n≤7) by omega)]
    unfold ridgeOffset
    split <;> omega

set_option maxHeartbeats 1000000 in
private theorem laterLabel_eq (k q p g n : Int) (hq : 3≤q) (hp : 0≤p)
    (hg : 2≤g) (hn : 1≤n) (hk : p+g+n=k+2) :
    laterLabel k q p g n = normalizedLayerOffset k q p g n := by
  unfold laterLabel normalizedLayerOffset stripOffsetFromNormalized
  simp only [show ¬(k=4 ∧ q=2 ∧ p=1 ∧ g=3) by omega, ite_false]
  by_cases hsmall : k≤3
  · simp only [hsmall,ite_true]
  rw [ite_eq_right hsmall,ite_eq_right hsmall]
  by_cases hp0 : p=0
  · simp only [hp0,ite_true]
  rw [ite_eq_right hp0,ite_eq_right hp0]
  by_cases hfour : k=4 ∧ g=2 ∧ p≤2
  · rw [ite_eq_left hfour,ite_eq_left hfour]
  rw [ite_eq_right hfour,ite_eq_right hfour]
  unfold stripPositiveOffset positiveStripOffset stripBaseOffset
  dsimp only
  by_cases hn5 : 5<n
  · simp (disch := omega) only [hn5,ite_true,ite_eq_right,true_or]
  rw [ite_eq_right hn5,ite_eq_left (by omega : n≤5)]
  by_cases hshort : p=1 ∨ g≤5
  · rw [ite_eq_left hshort]
    rcases hshort with h | h
    · subst p
      simp (disch := omega) only [ite_eq_right,ite_true]
    · rw [show max g 5=5 by omega]
      simp (disch := omega) only [ite_eq_right,Int.sub_add_cancel]
      split <;> omega
  rw [ite_eq_right hshort,show max g 5=g by omega]
  by_cases hq3 : q=3
  · rw [ite_eq_left (Or.inl hq3 : q=3 ∨ n=5),ite_eq_left (show n>5 ∨ q-2-p<0 ∧ q≤3 by omega)]; omega
  by_cases hn' : n=5
  · rw [ite_eq_left (Or.inr hn' : q=3 ∨ n=5)]
    simp (disch := omega) only [ite_eq_right]; omega
  rw [ite_eq_right (show ¬ (q=3 ∨ n=5) by omega),ite_eq_right (show ¬ (n>5 ∨ q-2-p<0 ∧ q≤3) by omega),ite_eq_right (show ¬ p=1 by omega)]
  by_cases hg6 : g=6
  · subst g
    rw [ite_eq_left (show (6:Int)=6 by rfl),ite_eq_left (show n≤4 ∧ min p (6-4)=2 by omega),show n-5+6=n+1 by omega]
    exact sixRidge_eq k q p n (by omega) (by omega) (by omega) hk
  rw [ite_eq_right hg6]
  by_cases hp2 : p=2
  · rw [ite_eq_left hp2,ite_eq_left (show n≤4 ∧ min p (g-4)=2 by omega),ite_eq_right (show ¬ (g=6 ∧ q-2-p<0 ∧ q+n≤7) by omega)]
    unfold ridgeOffset
    have H : p+n+n%2+(if p≤4 ∧ n≤2 then 2 else 0)=6 := by split <;> omega
    rw [H]; congr 1 <;> omega
  · rw [ite_eq_right hp2,ite_eq_right (show ¬ (n≤4 ∧ min p (g-4)=2) by omega)]; omega

-- Initial layer in the original board remainders; no circular chart required.
private def initialLabel (k r s : Int) : Int :=
  if k=2 then 0
  else if k=3 then 2*s
  else if k=4 then if s=0 then 1 else if s=1 then 3 else 2
  else if s≤4 then max (s+1) (r-3) else s-4

set_option maxHeartbeats 1000000 in
private theorem initialLabel_eq (k r s : Int) (hs : 0≤s) (hrs : s<r) (hr : r<k) :
    initialLabel k r s = stripOffset k 2 r s := by
  rw [stripOffset_eq_normalized]
  unfold normalizeStrip
  dsimp only
  rw [emod_negative (k+2) (2-s-3) (by omega) (by omega)]
  rw [ite_eq_right (show ¬ 2-s-3+(k+2)<r-s+1 by omega)]
  unfold initialLabel stripOffsetFromNormalized stripPositiveOffset positiveStripOffset stripBaseOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
  repeat' first | omega | split

-- Candidate only needs the legal-strip domain.
private def stripLabel (k q r s : Int) : Int :=
  if q=2 then initialLabel k r s else
    normalizeStrip k (q-s-3) (r-s+1) (laterLabel k q)

private theorem stripLabel_eq (k q r s : Int) (hq : 2≤q) (hs : 0≤s) (hrs : s<r) (hr : r<k) :
    stripLabel k q r s = stripOffset k q r s := by
  unfold stripLabel
  split
  · rename_i h; subst q; exact initialLabel_eq k r s hs hrs hr
  · rw [stripOffset_eq_normalizedLayer k q r s hq hs hrs hr]
    unfold normalizeStrip
    dsimp only
    have hz0 := Int.emod_nonneg (q-s-3) (show k+2≠0 by omega)
    have hz1 := Int.emod_lt_of_pos (q-s-3) (show 0<k+2 by omega)
    apply laterLabel_eq <;> first | omega | (split <;> omega)

-- The candidate's specification uses the two circular endpoints directly.
private def circularLabel (k q r s : Int) : Int :=
  if q=2 then initialLabel k r s else
    let L := k+2
    let x := (q-s-3)%L
    let y := (q-r-4)%L
    let a := min x y
    let b := max x y
    laterLabel k q a (b-a) (L-b)

private theorem circularLabel_eq (k q r s : Int) (hq : 2≤q) (hs : 0≤s) (hrs : s<r) (hr : r<k) :
    circularLabel k q r s = stripOffset k q r s := by
  rw [← stripLabel_eq k q r s hq hs hrs hr]
  unfold circularLabel stripLabel
  by_cases h : q=2
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    rw [show q-r-4=q-s-3-(r-s+1) by omega]
    let L := k+2
    let raw := q-s-3
    let hgap := r-s+1
    let z := raw % L
    have hL : 0 < L := by dsimp [L]; omega
    have hz0 : 0 ≤ z := Int.emod_nonneg raw (by omega)
    have hzU : z < L := Int.emod_lt_of_pos raw hL
    have hmod : (raw-hgap)%L = (z-hgap)%L := (Int.emod_sub_emod raw L hgap).symm
    change laterLabel k q (min z ((raw-hgap)%L))
      (max z ((raw-hgap)%L) - min z ((raw-hgap)%L)) (L-max z ((raw-hgap)%L)) =
      laterLabel k q (if z<hgap then z else z-hgap)
        (if z<hgap then L-hgap else hgap)
        (L-(if z<hgap then z else z-hgap)-(if z<hgap then L-hgap else hgap))
    rw [hmod, emod_centered L (z-hgap) (by dsimp [hgap,L] at *; omega) (by dsimp [hgap,L] at *; omega)]
    by_cases hz : z<hgap
    · simp only [ite_eq_left hz, ite_eq_left (show z-hgap<0 by omega)]
      congr 1 <;> omega
    · simp only [ite_eq_right hz, ite_eq_right (show ¬ z-hgap<0 by omega)]
      congr 1 <;> omega

private theorem sixGap_eq (q p n : Int) (_hq : 4 ≤ q) (hn : 1 ≤ n ∧ n ≤ 4) :
    sixGap q p n = sixRidge q p n := by
  unfold sixGap sixRidge
  dsimp only
  by_cases h : q ≤ p+1 ∧ q+n ≤ 7
  · simp only [ite_eq_left h]
    by_cases h6 : q=6 <;> simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · simp only [ite_eq_right h]
    split <;> split <;> omega

private theorem mature_eq (k q p g n : Int) (hq : 4 ≤ q) (hp : 0 ≤ p)
    (_hg : 2 ≤ g) (hn : 1 ≤ n) (hk : p+g+n=k+2) :
    mature k q p g n = laterLabel k q p g n := by
  unfold mature laterLabel
  by_cases hsmall : k≤3
  · simp only [hsmall,ite_true]
  simp only [hsmall,ite_false]
  by_cases hp0 : p=0
  · simp only [hp0,ite_true]
  simp only [hp0,ite_false]
  by_cases h4 : k=4 ∧ g=2
  · rw [ite_eq_left h4]
    repeat' first | omega | split
  rw [ite_eq_right h4, ite_eq_right (show ¬ (k=4 ∧ g=2 ∧ p≤2) by omega)]
  by_cases h5 : n>5
  · simp only [h5,ite_true]
  simp only [h5,ite_false]
  by_cases hshort : p=1 ∨ g≤5
  · simp only [hshort,ite_true]
  simp only [hshort,ite_false]
  by_cases hn4 : n≤4
  · rw [ite_eq_right (show ¬ (q=3 ∨ n=5) by omega)]
    simp only [hn4,true_and]
    by_cases hg6 : g=6
    · simp only [hg6,ite_true]; exact sixGap_eq q p n hq ⟨hn,hn4⟩
    · simp only [hg6,ite_false]
  · rw [ite_eq_left (show q=3 ∨ n=5 by omega)]
    simp only [hn4,false_and,ite_false]

set_option maxHeartbeats 1000000 in
private theorem opening_eq (k q r s : Int) (hq : 2 ≤ q) (hq' : q ≤ 3)
    (hs : 0 ≤ s) (hrs : s < r) (hr : r < k) :
    opening k q r s = stripOffset k q r s := by
  by_cases h : q=2
  · subst q
    rw [← initialLabel_eq k r s hs hrs hr]
    unfold opening initialLabel
    dsimp only
    repeat' first | omega | split
  have h3 : q=3 := by omega
  subst q
  rw [stripOffset_eq_normalizedLayer k 3 r s hq hs hrs hr]
  unfold normalizeStrip
  dsimp only
  rw [show (3:Int)-s-3 = -s by omega]
  by_cases hs0 : s=0
  · subst s
    have hz : -(0:Int) % (k+2) < r-0+1 := by simp; omega
    rw [ite_eq_left hz, ite_eq_left hz]
    simp only [Int.neg_zero, Int.zero_emod]
    rw [← laterLabel_eq k 3 0 (k+2-(r-0+1)) (k+2-0-(k+2-(r-0+1))) (by omega) (by omega) (by omega) (by omega) (by omega)]
    unfold opening laterLabel
    dsimp only
    repeat' first | omega | split
  · rw [emod_negative (k+2) (-s) (by omega) (by omega)]
    rw [ite_eq_right (show ¬ -s+(k+2)<r-s+1 by omega)]
    rw [← laterLabel_eq k 3 _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    unfold opening laterLabel
    dsimp only
    repeat' first | omega | split

private theorem strip_eq (k q r s : Int) (hq : 2 ≤ q) (hs : 0 ≤ s)
    (hrs : s < r) (hr : r < k) : strip k q r s = stripOffset k q r s := by
  unfold strip
  by_cases h : q≤3
  · rw [ite_eq_left h]; exact opening_eq k q r s hq h hs hrs hr
  rw [ite_eq_right h, ← circularLabel_eq k q r s hq hs hrs hr]
  unfold circularLabel
  rw [ite_eq_right (show ¬ q=2 by omega)]
  dsimp only
  apply mature_eq k q _ _ _ (by omega)
  · have hx := Int.emod_nonneg (q-s-3) (show k+2≠0 by omega)
    have hy := Int.emod_nonneg (q-r-4) (show k+2≠0 by omega)
    omega
  · let L := k+2
    let raw := q-s-3
    let d := r-s+1
    let z := raw%L
    have hz0 : 0≤z := Int.emod_nonneg raw (show L≠0 by dsimp [L]; omega)
    have hzU : z<L := Int.emod_lt_of_pos raw (show 0<L by dsimp [L]; omega)
    have hd : 2≤d ∧ d≤L-2 := by dsimp [L,d]; omega
    have hmod : (raw-d)%L = (z-d)%L := (Int.emod_sub_emod raw L d).symm
    rw [show q-r-4=raw-d by dsimp [raw,d]; omega]
    change 2 ≤ max z ((raw-d)%L)-min z ((raw-d)%L)
    rw [hmod,emod_centered L (z-d) (by omega) (by omega)]
    split <;> omega
  · have hx := Int.emod_lt_of_pos (q-s-3) (show 0<k+2 by omega)
    have hy := Int.emod_lt_of_pos (q-r-4) (show 0<k+2 by omega)
    omega
  · omega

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
