import CastleNim.Formula

namespace CastleNim.SpecExperiment

-- For later layers the only time-dependent long-gap ridge is gap six.
def sixRidge (q p n : Int) : Int :=
  let S := p+n
  if q≤p+1 ∧ q+n≤7 then
    if q=6 then S + (if p=5 then 2 else 0)
    else max (q+2) (S+q%2)
  else S+n%2+(if p≤4 ∧ n≤2 then 2 else 0)

-- A chart of the mature bands, with the transition in layer three explicit.
def laterLabel (k q p g n : Int) : Int :=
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
theorem laterLabel_eq (k q p g n : Int) (hq : 3≤q) (hp : 0≤p)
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
def initialLabel (k r s : Int) : Int :=
  if k=2 then 0
  else if k=3 then 2*s
  else if k=4 then if s=0 then 1 else if s=1 then 3 else 2
  else if s≤4 then max (s+1) (r-3) else s-4

set_option maxHeartbeats 1000000 in
theorem initialLabel_eq (k r s : Int) (hs : 0≤s) (hrs : s<r) (hr : r<k) :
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
def stripLabel (k q r s : Int) : Int :=
  if q=2 then initialLabel k r s else
    normalizeStrip k (q-s-3) (r-s+1) (laterLabel k q)

theorem stripLabel_eq (k q r s : Int) (hq : 2≤q) (hs : 0≤s) (hrs : s<r) (hr : r<k) :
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

end CastleNim.SpecExperiment
