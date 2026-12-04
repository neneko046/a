import CastleNim.Strip.Image

namespace CastleNim.Strip.Image

/-- Successors in band coordinates. The wrap case is a column, the two
    non-wrapping forward families are rows, and the backward family is a column. -/
def SuccessorImage (k p h n m : Int) : Prop :=
  (p=0 ∧ ColImage k 1 1 (h-1) m) ∨
  (1≤p ∧ RowImage k (p-1) (n+1) (n+h-1) m) ∨
  ColImage k (n+1) 0 (p-1) m ∨ RowImage k (p+h-1) 1 (n-1) m

open CastleNim.Strip.Chord in
theorem successorImage_iff (k p h n m : Int) (hp : 0≤p) (hh : 2≤h ∧ h≤k)
    (hn : 1≤n) (hk : k+2=p+h+n) :
    SuccessorImage k p h n m ↔ ∃ x y, IsChordMove k p (p+h) x y ∧
      Stationary.bandOffset x (y-x) (k+2-y) = m := by
  unfold SuccessorImage
  constructor
  · rintro (⟨h0,H⟩|⟨h1,H⟩|H|H)
    · obtain ⟨x,hx,hx',hv⟩ := (colImage_iff k 1 1 (h-1) m (by omega) (by omega) (by omega)).mp H
      refine ⟨x,k+1,by unfold IsChordMove; omega,?_⟩
      rw [show k+2-(k+1)=1 by omega]
      rw [show k+2-x-1=k+1-x by omega] at hv
      exact hv
    · obtain ⟨t,ht,ht',hv⟩ := (rowImage_iff k (p-1) (n+1) (n+h-1) m (by omega) (by omega) (by omega)).mp H
      refine ⟨p-1,k+2-t,by unfold IsChordMove; omega,?_⟩
      rw [show k+2-(k+2-t)=t by omega]
      rw [show k+2-(p-1)-t=k+2-t-(p-1) by omega] at hv
      exact hv
    · obtain ⟨x,hx,hx',hv⟩ := (colImage_iff k (n+1) 0 (p-1) m (by omega) (by omega) (by omega)).mp H
      refine ⟨x,p+h-1,by unfold IsChordMove; omega,?_⟩
      rw [show k+2-(p+h-1)=n+1 by omega]
      rw [show k+2-x-(n+1)=p+h-1-x by omega] at hv
      exact hv
    · obtain ⟨t,ht,ht',hv⟩ := (rowImage_iff k (p+h-1) 1 (n-1) m (by omega) (by omega) (by omega)).mp H
      refine ⟨p+h-1,k+2-t,by unfold IsChordMove; omega,?_⟩
      rw [show k+2-(k+2-t)=t by omega]
      rw [show k+2-(p+h-1)-t=k+2-t-(p+h-1) by omega] at hv
      exact hv
  · rintro ⟨x,y,hm,hv⟩
    unfold IsChordMove at hm
    rcases hm with ⟨h1,rfl,hy,hy'⟩|⟨h0,hx,hx',rfl⟩|⟨hx,hx',rfl⟩|⟨rfl,hy,hy'⟩
    · right; left; refine ⟨h1,?_⟩
      apply (rowImage_iff k (p-1) (n+1) (n+h-1) m (by omega) (by omega) (by omega)).mpr
      refine ⟨k+2-y,by omega,by omega,?_⟩
      rw [show k+2-(p-1)-(k+2-y)=y-(p-1) by omega]
      exact hv
    · left; refine ⟨h0,?_⟩
      apply (colImage_iff k 1 1 (h-1) m (by omega) (by omega) (by omega)).mpr
      refine ⟨x,hx,by omega,?_⟩
      rw [show k+2-(k+1)=1 by omega] at hv
      rw [show k+2-x-1=k+1-x by omega]
      exact hv
    · right; right; left
      apply (colImage_iff k (n+1) 0 (p-1) m (by omega) (by omega) (by omega)).mpr
      refine ⟨x,hx,by omega,?_⟩
      rw [show k+2-x-(n+1)=p+h-1-x by omega,← show k+2-(p+h-1)=n+1 by omega]
      exact hv
    · right; right; right
      apply (rowImage_iff k (p+h-1) 1 (n-1) m (by omega) (by omega) (by omega)).mpr
      refine ⟨k+2-y,by omega,by omega,?_⟩
      rw [show k+2-(p+h-1)-(k+2-y)=y-(p+h-1) by omega]
      exact hv

/-- The diagonal and second-column values of a short-margin ridge. -/
def diag (p n : Int) : Int := if n=4 ∨ p=3 then 6 else ridge (p-1) (n+1)
def extra (p n : Int) : Int := if n=4 then p+n-1 else max (p+n-1) 6

theorem ridge_left (p n m : Int) (hp : 3≤p) (hn : 1≤n ∧ n≤4) :
    RowImage (p+n+4) (p-1) (n+1) (n+5) m ↔
      (1≤m ∧ m≤n) ∨ (n+2≤m ∧ m≤5) ∨ m=diag p n := by
  unfold RowImage diag
  dsimp only
  rw [show p+n+4-3-(p-1)=n+2 by omega,show n+2-1=n+1 by omega]
  simp only [show ¬ p-1=0 by omega, show 1≤p-1 by omega, show ¬ p-1=1 by omega,
    false_and, false_or, true_and, show ¬ n+1≤min (n+5) (min 4 (n+2-2)) by omega, and_false]
  by_cases h4 : n=4 <;> by_cases h3 : p=3 <;>
    simp only [h4,h3,true_or,or_true,false_or,ite_true,ite_false,show max (n+2) 6=6 by omega] <;> omega

theorem ridge_back (p n m : Int) (hp : 3≤p) (hn : 1≤n ∧ n≤4) :
    ColImage (p+n+4) (n+1) 0 (p-1) m ↔
      m=0 ∨ m=n+1 ∨ m=diag p n ∨ (4≤p ∧ m=extra p n) ∨ (n+3≤m ∧ m≤p+n-2) := by
  unfold ColImage diag extra
  dsimp only
  rw [show p+n+4+2-(n+1)=p+5 by omega, show p+n+4-5=p+n-1 by omega,
    show p+5-6=p-1 by omega,show p+n+4-3-m=p+n+1-m by omega]
  simp only [show ¬ 5<n+1 by omega, show n+1≤5 by omega,
    show (0:Int)≤p-1 by omega, show (0:Int)≤1 by omega,show 1≤p-1 by omega,
    true_and, false_and, false_or, true_or]
  by_cases h4 : n=4 <;> by_cases h3 : p=3 <;>
    simp [h4,h3] <;> omega

theorem ridge_forward (p n m : Int) (hp : 3≤p) (hn : 1≤n ∧ n≤4) :
    RowImage (p+n+4) (p+5) 1 (n-1) m ↔ 1≤m ∧ m≤n-1 := by
  unfold RowImage
  dsimp only
  rw [show p+n+4-3-(p+5)=n-4 by omega]
  simp only [show ¬ p+5=0 by omega, show ¬ p+5=1 by omega,
    show ¬ p+5=2 by omega, show 1≤p+5 by omega, false_and, false_or, true_and]
  omega

/-- Exact image of a ridge: one initial interval and at most two points. -/
theorem ridge_image (p n m : Int) (hp : 3≤p) (hn : 1≤n ∧ n≤4) :
    SuccessorImage (p+n+4) p 6 n m ↔
      (0≤m ∧ m≤max 5 (p+n-2)) ∨ m=diag p n ∨ (4≤p ∧ m=extra p n) := by
  unfold SuccessorImage
  rw [show n+6-1=n+5 by omega,show p+6-1=p+5 by omega,
    ridge_left p n m hp hn,ridge_back p n m hp hn,ridge_forward p n m hp hn]
  simp only [show ¬ p=0 by omega,false_and,false_or,show 1≤p by omega,true_and]
  by_cases h4 : n=4
  · have hd : diag p n=6 := by simp [diag,h4]
    rw [hd]
    omega
  · omega

/-- Mex of the compact ridge image, with no enumeration of chord moves. -/
theorem ridge_mex (p n : Int) (hp : 3≤p) (hn : 1≤n ∧ n≤4) :
    ¬ SuccessorImage (p+n+4) p 6 n (ridge p n) ∧
    ∀ m, 0≤m → m<ridge p n → SuccessorImage (p+n+4) p 6 n m := by
  have hn' : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  have hp' : p=3 ∨ p=4 ∨ p=5 ∨ 6≤p := by omega
  constructor
  · rw [ridge_image p n _ hp hn]
    rcases hn' with rfl|rfl|rfl|rfl <;> rcases hp' with rfl|rfl|rfl|hp' <;>
      simp [ridge,diag,extra] <;>
      (try simp [show ¬ p≤4 by omega, show ¬ p-1≤4 by omega]) <;> omega
  · intro m hm hlt
    rw [ridge_image p n _ hp hn]
    rcases hn' with rfl|rfl|rfl|rfl <;> rcases hp' with rfl|rfl|rfl|hp' <;>
      simp [ridge,diag,extra] at hlt ⊢ <;>
      (try simp [show ¬ p≤4 by omega, show ¬ p-1≤4 by omega] at hlt ⊢) <;> omega

end CastleNim.Strip.Image
