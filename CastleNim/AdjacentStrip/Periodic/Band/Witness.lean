import CastleNim.AdjacentStrip.Periodic.Value

namespace CastleNim.AdjacentStrip.Periodic.Band

theorem witness (p h n m : Int) (hp : 0 ≤ p) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (hm0 : 0 ≤ m) (hm : m < bandOffset p h n) :
    (∃ j : Int, 2 ≤ j ∧ j ≤ h ∧ bandOffset (p-1) j (n+h+1-j) = m) ∨
    (∃ y : Int, 0 ≤ y ∧ y < p ∧ bandOffset y (p+h-1-y) (n+1) = m) ∨
    (∃ e : Int, 1 ≤ e ∧ e < n ∧ bandOffset (p+h-1) (n+1-e) e = m) := by
  have hp1 : 1 ≤ p := by
    by_cases hz : p=0
    · simp [bandOffset,hz] at hm
      omega
    · omega
  by_cases hz : m=0
  · exact Or.inr (Or.inl ⟨0,by omega,by omega,by simp [bandOffset,hz]⟩)
  by_cases hn5 : 5 < n
  · have H : m < n-5 := by simpa [bandOffset,show p≠0 by omega,hn5] using hm
    refine Or.inr (Or.inr ⟨m+5,by omega,by omega,?_⟩)
    simp (disch := omega) only [bandOffset,ite_eq_left,ite_eq_right]
    omega
  by_cases hlo : p=1 ∨ h≤5
  · have H : m < n := by simpa [bandOffset,show p≠0 by omega,hn5,hlo] using hm
    refine Or.inr (Or.inr ⟨m,by omega,by omega,?_⟩)
    simp (disch := omega) only [bandOffset,ite_eq_left,ite_eq_right]
  by_cases hmb : m < n+h-5
  · refine Or.inl ⟨n+h-4-m,by omega,by omega,?_⟩
    simp (disch := omega) only [bandOffset,ite_eq_left,ite_eq_right]
    omega
  have Hbase : m < (if h=6 ∧ n≤4 then
      p+n+n%2+(if p≤4 ∧ n≤2 then 2 else 0)
      else if p=2 ∧ n≤4 then max (n+h-5) 6 else n+h-5) := by
    simpa only [bandOffset, ite_eq_right (show p≠0 by omega), ite_eq_right hn5, ite_eq_right hlo] using hm
  have hex : n≤4 ∧ (h=6 ∨ p=2) := by
    by_cases h1 : h=6 ∧ n≤4
    · omega
    by_cases h2 : p=2 ∧ n≤4
    · omega
    · rw [ite_eq_right h1, ite_eq_right h2] at Hbase
      omega
  by_cases hh6 : h=6
  · have H : m < p+n+n%2+(if p≤4 ∧ n≤2 then 2 else 0) := by
      rwa [ite_eq_left ⟨hh6,hex.1⟩] at Hbase
    by_cases heq : m=n+1
    · refine Or.inr (Or.inl ⟨1,by omega,by omega,?_⟩)
      simp [bandOffset,show ¬5 < n+1 by omega,heq]
    by_cases hm5 : m≤5
    · refine Or.inl ⟨n+7-m,by omega,by omega,?_⟩
      simp (disch := omega) only [bandOffset,ite_eq_left,ite_eq_right]
      omega
    by_cases hlin : 2≤p+n+1-m ∧ p+n+1-m≤p-1
    · refine Or.inr (Or.inl ⟨p+n+1-m,by omega,by omega,?_⟩)
      unfold bandOffset
      simp (disch := omega) only [ite_eq_left,ite_eq_right]
      repeat' first | omega | split
    by_cases hcorr : m=6 ∧ 4≤p ∧ n≤2
    · refine Or.inr (Or.inl ⟨2,by omega,by omega,?_⟩)
      simp [bandOffset,show ¬5 < n+1 by omega,show ¬p+h-1-2≤5 by omega,
        show p+h-1-2≠6 by omega,show n+1≤4 by omega]
      omega
    · refine Or.inr (Or.inl ⟨p-1,by omega,by omega,?_⟩)
      unfold bandOffset
      simp (disch := omega) only [ite_eq_left,ite_eq_right]
      split at H <;> (repeat' first | omega | split)
  · have hp2 : p=2 := by omega
    have H : m < max (n+h-5) 6 := by
      rwa [ite_eq_right (by omega : ¬(h=6 ∧ n≤4)), ite_eq_left ⟨hp2,hex.1⟩] at Hbase
    refine Or.inl ⟨n+h+1-m,by omega,by omega,?_⟩
    simp (disch := omega) only [bandOffset,ite_eq_left,ite_eq_right]
    omega

end CastleNim.AdjacentStrip.Periodic.Band
