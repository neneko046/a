import CastleNim.Strip.Chord

namespace CastleNim.Strip.Image

open CastleNim.Strip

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

/-- Image along a fixed left endpoint, parameterized by the right margin.
    The first three clauses cover zero, the long margin, and the short
    ordinary band; the rest are plateaus or isolated ridge values. -/
def RowImage (k p lo hi m : Int) : Prop :=
  let T := k-3-p
  (p=0 ∧ lo≤hi ∧ m=0) ∨
  (1≤p ∧ 1≤m ∧ lo≤m+5 ∧ m+5≤hi) ∨
  (1≤p ∧ lo≤m ∧ m≤hi ∧ m≤5 ∧ (p=1 ∨ T≤m)) ∨
  (2≤p ∧ lo≤5 ∧ 5≤hi ∧ 5<T ∧ m=T) ∨
  (p=2 ∧ lo≤min hi (min 4 (T-1)) ∧ m=max T 6) ∨
  (3≤p ∧ lo≤min hi (min 4 (T-2)) ∧ m=T) ∨
  (3≤p ∧ lo≤T-1 ∧ T-1≤hi ∧ T-1≤4 ∧ m=ridge p (T-1))

/-- Image along a fixed right endpoint, parameterized by the left endpoint. -/
def ColImage (k n lo hi m : Int) : Prop :=
  let B := k+2-n
  let P := k-3-m
  (lo≤0 ∧ 0≤hi ∧ m=0) ∨
  (5<n ∧ max lo 1≤hi ∧ m=n-5) ∨
  (n≤5 ∧ m=n ∧ (lo≤1 ∧ 1≤hi ∨ max lo (max 1 (B-5))≤hi)) ∨
  (n≤4 ∧ lo≤2 ∧ 2≤hi ∧ 6≤B-2 ∧ m=max (k-5) 6) ∨
  (n≤4 ∧ 3≤B-6 ∧ lo≤B-6 ∧ B-6≤hi ∧ m=ridge (B-6) n) ∨
  (n≤5 ∧ 2≤P ∧ lo≤P ∧ P≤hi ∧ 6≤B-P ∧ (n=5 ∨ (3≤P ∧ 7≤B-P)))

theorem rowImage_iff (k p lo hi m : Int) (hp : 0≤p) (hlo : 1≤lo)
    (hhi : hi≤k-p) :
    RowImage k p lo hi m ↔ ∃ n, lo≤n ∧ n≤hi ∧ Stationary.bandOffset p (k+2-p-n) n = m := by
  unfold RowImage
  dsimp only
  constructor
  · intro H
    rcases H with H|H|H|H|H|H|H
    · refine ⟨lo, by omega, by omega, ?_⟩
      rw [band_eq p _ lo hp (by omega) hlo]
      simp (disch := omega) only [ite_eq_left]
      omega
    · refine ⟨m+5, by omega, by omega, ?_⟩
      rw [band_eq p _ _ hp (by omega) (by omega)]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      omega
    · refine ⟨m, by omega, by omega, ?_⟩
      rw [band_eq p _ _ hp (by omega) (by omega)]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · refine ⟨5, by omega, by omega, ?_⟩
      rw [band_eq p _ _ hp (by omega) (by omega)]
      simp (disch := omega) only [ite_eq_right]
      omega
    · refine ⟨lo, by omega, by omega, ?_⟩
      rw [band_eq p _ _ hp (by omega) hlo]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [show k+2-p-lo+lo-5=k-3-p by omega]
      omega
    · refine ⟨lo, by omega, by omega, ?_⟩
      rw [band_eq p _ _ hp (by omega) hlo]
      simp (disch := omega) only [ite_eq_right]
      omega
    · refine ⟨k-3-p-1, by omega, by omega, ?_⟩
      rw [band_eq p _ _ hp (by omega) (by omega)]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      exact H.2.2.2.2.symm
  · rintro ⟨n,hl,hu,hv⟩
    rw [band_eq p _ _ hp (by omega) (by omega)] at hv
    split at hv
    · left; omega
    · split at hv
      · right; left; omega
      · split at hv
        · right; right; left; omega
        · split at hv
          · right; right; right; right; left
            rw [show k+2-p-n+n-5=k-3-p by omega] at hv
            omega
          · split at hv
            · right; right; right; right; right; right
              have hn : n=k-3-p-1 := by omega
              subst n
              refine ⟨by omega,by omega,by omega,by omega, hv.symm⟩
            · by_cases h5 : n=5
              · right; right; right; left; omega
              · right; right; right; right; right; left; omega

theorem colImage_iff (k n lo hi m : Int) (hn : 1≤n) (hlo : 0≤lo)
    (hhi : hi≤k-n) :
    ColImage k n lo hi m ↔ ∃ p, lo≤p ∧ p≤hi ∧ Stationary.bandOffset p (k+2-p-n) n = m := by
  unfold ColImage
  dsimp only
  constructor
  · intro H
    rcases H with H|H|H|H|H|H
    · refine ⟨0, by omega, by omega, ?_⟩
      rw [band_eq 0 _ n (by omega) (by omega) hn]
      simp only [ite_true]
      omega
    · let p := max lo 1
      have hp : 1≤p ∧ lo≤p ∧ p≤hi := by dsimp [p]; omega
      refine ⟨p, hp.2.1, hp.2.2, ?_⟩
      rw [band_eq p _ n (by omega) (by omega) hn]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      omega
    · rcases H with ⟨hN,hm,H|H⟩
      · refine ⟨1, by omega, by omega, ?_⟩
        rw [band_eq 1 _ n (by omega) (by omega) hn]
        rw [ite_eq_right (by omega : ¬ (1:Int)=0), ite_eq_right (by omega : ¬ 5<n),
          ite_eq_left (by omega : (1:Int)=1 ∨ k+2-1-n≤5)]
        omega
      · let p := max lo (max 1 (k+2-n-5))
        have hp : 1≤p ∧ lo≤p ∧ p≤hi ∧ k+2-p-n≤5 := by dsimp [p]; omega
        refine ⟨p, hp.2.1, hp.2.2.1, ?_⟩
        rw [band_eq p _ n (by omega) (by omega) hn]
        simp (disch := omega) only [ite_eq_left, ite_eq_right]
        omega
    · refine ⟨2, by omega, by omega, ?_⟩
      rw [band_eq 2 _ n (by omega) (by omega) hn]
      rw [ite_eq_right (by omega : ¬ (2:Int)=0), ite_eq_right (by omega : ¬ 5<n),
        ite_eq_right (by omega : ¬ ((2:Int)=1 ∨ k+2-2-n≤5)),
        ite_eq_left (by omega : (2:Int)=2 ∧ n≤4)]
      rw [show k+2-2-n+n-5=k-5 by omega]
      omega
    · refine ⟨k+2-n-6, by omega, by omega, ?_⟩
      rw [band_eq _ _ n (by omega) (by omega) hn]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      exact H.2.2.2.2.symm
    · refine ⟨k-3-m, by omega, by omega, ?_⟩
      rw [band_eq _ _ n (by omega) (by omega) hn]
      simp (disch := omega) only [ite_eq_right]
      omega
  · rintro ⟨p,hl,hu,hv⟩
    rw [band_eq p _ _ (by omega) (by omega) hn] at hv
    split at hv
    · left; omega
    · split at hv
      · right; left; omega
      · split at hv
        · right; right; left; omega
        · split at hv
          · right; right; right; left
            rw [show k+2-p-n+n-5=k-5 by omega] at hv
            omega
          · split at hv
            · right; right; right; right; left
              have hp : p=k+2-n-6 := by omega
              subst p
              exact ⟨by omega,by omega,by omega,by omega,hv.symm⟩
            · right; right; right; right; right; omega

end CastleNim.Strip.Image
