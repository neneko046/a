import CastleNim.Strip.Chord

namespace CastleNim.Strip.Truncated
open CastleNim.Strip.Chord

/-- The only nonconstant correction on the short-margin ridge. -/
def ridge (p n : Int) : Int := p+n+n%2+(if p≤4 ∧ n≤2 then 2 else 0)

/-- Equivalent presentation of the stationary label; the ridge at p = 2
    is subsumed by the exceptional plateau. -/
theorem band_eq (p h n : Int) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) :
    Stationary.bandOffset p h n =
      if p=0 then 0
      else if 5<n then n-5
      else if p=1 ∨ h≤5 then n
      else if p=2 ∧ n≤4 then max (h+n-5) 6
      else if h=6 ∧ n≤4 then ridge p n
      else h+n-5 := by
  unfold Stationary.bandOffset ridge
  repeat' first | rfl | omega | split


/-- Direct coverage of the relevant lower interval, except the ridge. -/
private theorem ordinary_coverage (p h n m : Int) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n)
    (hm : 0≤m) (hlt : m<Stationary.bandOffset p h n)
    (hord : ¬ (3≤p ∧ h=6 ∧ n≤4)) :
    ∃ x y, IsChordMove (p+h+n-2) p (p+h) x y ∧
      Stationary.bandOffset x (y-x) (p+h+n-y) = m := by
  rw [band_eq p h n hp hh hn] at hlt
  by_cases hz : p=0
  · simp [hz] at hlt; omega
  have hp1 : 1≤p := by omega
  by_cases hm0 : m=0
  · refine ⟨0,p+h-1,by unfold IsChordMove; omega,?_⟩
    simp [Stationary.bandOffset,hm0]
  have hm1 : 1≤m := by omega
  rw [ite_eq_right hz] at hlt
  by_cases hn5 : 5<n
  · rw [ite_eq_left hn5] at hlt
    refine ⟨p+h-1,p+h+n-(m+5),by unfold IsChordMove; omega,?_⟩
    rw [show p+h+n-(p+h+n-(m+5))=m+5 by omega]
    rw [band_eq _ _ _ (by omega) (by omega) (by omega)]
    simp (disch := omega) only [ite_eq_right,ite_eq_left]
    omega
  rw [ite_eq_right hn5] at hlt
  by_cases hsmall : p=1 ∨ h≤5
  · rw [ite_eq_left hsmall] at hlt
    refine ⟨p+h-1,p+h+n-m,by unfold IsChordMove; omega,?_⟩
    rw [show p+h+n-(p+h+n-m)=m by omega]
    rw [band_eq _ _ _ (by omega) (by omega) hm1]
    simp (disch := omega) only [ite_eq_right,ite_eq_left]
  rw [ite_eq_right hsmall] at hlt
  by_cases hspecial : p=2 ∧ n≤4
  · rw [ite_eq_left hspecial] at hlt
    by_cases hl : m<h+n-5
    · refine ⟨p-1,p+h+n-(m+5),by unfold IsChordMove; omega,?_⟩
      rw [show p+h+n-(p+h+n-(m+5))=m+5 by omega]
      rw [band_eq _ _ _ (by omega) (by omega) (by omega)]
      simp (disch := omega) only [ite_eq_right,ite_eq_left]
      omega
    · refine ⟨p-1,p+h+n-m,by unfold IsChordMove; omega,?_⟩
      rw [show p+h+n-(p+h+n-m)=m by omega]
      rw [band_eq _ _ _ (by omega) (by omega) hm1]
      simp (disch := omega) only [ite_eq_right,ite_eq_left]
  rw [ite_eq_right hspecial,ite_eq_right (by omega : ¬(h=6 ∧ n≤4))] at hlt
  refine ⟨p-1,p+h+n-(m+5),by unfold IsChordMove; omega,?_⟩
  rw [show p+h+n-(p+h+n-(m+5))=m+5 by omega]
  rw [band_eq _ _ _ (by omega) (by omega) (by omega)]
  simp (disch := omega) only [ite_eq_right,ite_eq_left]
  omega

/-- Direct exclusion, without exact image formulas. -/
private theorem exclusion (p h n x y : Int) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n)
    (hm : IsChordMove (p+h+n-2) p (p+h) x y)
    (hvalid : 2≤p+n) :
    Stationary.bandOffset x (y-x) (p+h+n-y) ≠ Stationary.bandOffset p h n := by
  unfold IsChordMove at hm
  have hx : 0≤x := by omega
  have hy : 2≤y-x := by omega
  have hy' : 1≤p+h+n-y := by omega
  rw [band_eq p h n hp hh hn,band_eq x _ _ hx hy hy']
  unfold ridge
  intro he
  rcases hm with hm|hm|hm|hm <;>
    repeat' first | omega | split at he

/-- The short-margin ridge needs only two witnesses above the ordinary prefix. -/
private theorem ridge_coverage (p n m : Int) (hp : 3≤p) (hn : 1≤n ∧ n≤4)
    (hm : 0≤m) (hlt : m<ridge p n) :
    ∃ x y, IsChordMove (p+n+4) p (p+6) x y ∧
      Stationary.bandOffset x (y-x) (p+n+6-y) = m := by
  by_cases hm0 : m=0
  · refine ⟨0,p+5,by unfold IsChordMove; omega,?_⟩
    simp [Stationary.bandOffset,hm0]
  by_cases hlow : m≤n
  · refine ⟨p-1,p+n+6-(m+5),by unfold IsChordMove; omega,?_⟩
    rw [show p+n+6-(p+n+6-(m+5))=m+5 by omega]
    rw [band_eq _ _ _ (by omega) (by omega) (by omega)]
    simp (disch := omega) only [ite_eq_right,ite_eq_left]
    omega
  by_cases hnext : m=n+1
  · refine ⟨1,p+5,by unfold IsChordMove; omega,?_⟩
    rw [show p+n+6-(p+5)=n+1 by omega]
    rw [band_eq _ _ _ (by omega) (by omega) (by omega)]
    simp (disch := omega) only [ite_eq_right, true_or, ite_true]
    omega
  by_cases h5 : m≤5
  · refine ⟨p-1,p+n+6-m,by unfold IsChordMove; omega,?_⟩
    rw [show p+n+6-(p+n+6-m)=m by omega]
    rw [band_eq _ _ _ (by omega) (by omega) (by omega)]
    simp (disch := omega) only [ite_eq_right,ite_eq_left]
  by_cases hbase : m≤p+n-2
  · refine ⟨p+n+1-m,p+5,by unfold IsChordMove; omega,?_⟩
    rw [show p+n+6-(p+5)=n+1 by omega]
    rw [band_eq _ _ _ (by omega) (by omega) (by omega)]
    simp (disch := omega) only [ite_eq_right]
    omega
  have residual : (4≤p ∧ m=(if n=4 then p+n-1 else max (p+n-1) 6)) ∨
      m=(if n=4 ∨ p=3 then 6 else ridge (p-1) (n+1)) := by
    have hN : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    have hP : p=3 ∨ p=4 ∨ p=5 ∨ 6≤p := by omega
    rcases hN with rfl|rfl|rfl|rfl <;> rcases hP with rfl|rfl|rfl|hP <;>
      simp [ridge] at hlt ⊢ <;>
      (try simp [show ¬ p≤4 by omega,show ¬ p-1≤4 by omega] at hlt ⊢) <;> omega
  rcases residual with ⟨hp4,he⟩|he
  · refine ⟨2,p+5,by unfold IsChordMove; omega,?_⟩
    rw [show p+n+6-(p+5)=n+1 by omega]
    rw [band_eq _ _ _ (by omega) (by omega) (by omega),he]
    by_cases h4 : n=4 <;> simp (disch := omega) [h4] <;> omega
  · refine ⟨p-1,p+5,by unfold IsChordMove; omega,?_⟩
    rw [show p+n+6-(p+5)=n+1 by omega,show p+5-(p-1)=6 by omega]
    rw [band_eq _ _ _ (by omega) (by omega) (by omega),he]
    by_cases h4 : n=4 <;> by_cases h3 : p=3 <;>
      simp (disch := omega) [h4,h3] <;> omega

/-- The successor image, restricted to [0,F], is exactly [0,F). -/
theorem truncated_image (p h n m : Int) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n)
    (hvalid : 2≤p+n) (hm : 0≤m) (hle : m≤Stationary.bandOffset p h n) :
    (∃ x y, IsChordMove (p+h+n-2) p (p+h) x y ∧
      Stationary.bandOffset x (y-x) (p+h+n-y) = m) ↔ m<Stationary.bandOffset p h n := by
  constructor
  · rintro ⟨x,y,hmove,hvalue⟩
    have hne := exclusion p h n x y hp hh hn hmove hvalid
    omega
  · intro hlt
    by_cases hr : 3≤p ∧ h=6 ∧ n≤4
    · obtain ⟨hp3,rfl,hn4⟩ := hr
      rw [band_eq p 6 n hp (by omega) hn] at hlt
      simp (disch := omega) only [ite_eq_right, true_and, show n≤4 from hn4, ite_true] at hlt
      obtain ⟨x,y,hmove,hvalue⟩ := ridge_coverage p n m hp3 ⟨hn,hn4⟩ hm hlt
      rw [show p+6+n-2=p+n+4 by omega,show p+6+n=p+n+6 by omega]
      exact ⟨x,y,hmove,hvalue⟩
    · exact ordinary_coverage p h n m hp hh hn hm hlt hr

/-- Stationary mex directly in the existing ordered chord coordinates. -/
theorem stationary_mex (k a b : Int) (hv : IsValidChord k a b) :
    (∀ x y, IsChordMove k a b x y →
      Stationary.bandOffset x (y-x) (k+2-y) ≠ Stationary.bandOffset a (b-a) (k+2-b)) ∧
    (∀ m, 0≤m → m<Stationary.bandOffset a (b-a) (k+2-b) →
      ∃ x y, IsChordMove k a b x y ∧ Stationary.bandOffset x (y-x) (k+2-y)=m) := by
  unfold IsValidChord at hv
  have H (m : Int) (hm : 0≤m) (hle : m≤Stationary.bandOffset a (b-a) (k+2-b)) :=
    truncated_image a (b-a) (k+2-b) m (by omega) (by omega) (by omega) (by omega) hm hle
  simp only [show a+(b-a)=b by omega,show k+2-2=k by omega,
    show b+(k+2-b)=k+2 by omega] at H
  constructor
  · intro x y hmove
    have hx := exclusion a (b-a) (k+2-b) x y (by omega) (by omega) (by omega)
    simp only [show a+(b-a)=b by omega,show k+2-2=k by omega,
      show b+(k+2-b)=k+2 by omega] at hx
    exact hx hmove (by omega)
  · intro m hm hlt
    exact (H m hm (by omega)).mpr hlt

end CastleNim.Strip.Truncated
