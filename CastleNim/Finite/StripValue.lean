import CastleNim.Formula.Finite
namespace CastleNim.Finite

def HitsStripValue (k c r s m : Int) : Prop :=
  (∃ z : Int, s≤z ∧ z<k ∧ quotientOneValue k 2 r z=m) ∨
  (∃ z : Int, 0≤z ∧ z≤c ∧ quotientOneValue k 3 r z=m) ∨
  (∃ z : Int, r≤z ∧ z<k ∧ quotientOneValue k 2 z s=m) ∨
  m=0 ∨
  (∃ z : Int, 0≤z ∧ z≤c ∧ z<r ∧ boundaryStripValue c s z=m)

def StripValueImage (k c r s m : Int) : Prop :=
  (0≤m ∧ m<max (3+c+s) (r+1)) ∨ (r≥2 ∧ m=k+2) ∨ (s=0 ∧ m=k+3)

set_option maxHeartbeats 500000 in
theorem hitsStripValue_iff (k c r s m : Int) (hk : 2≤k) (hc : 0≤c ∧ c≤1) (hcase : c=0 ∨ 4≤k)
    (hs : 0≤s ∧ s≤c) (hr : s<r ∧ r<k) :
    HitsStripValue k c r s m ↔ StripValueImage k c r s m := by
  unfold HitsStripValue StripValueImage
  constructor
  · rintro (⟨z,hz0,hzk,hz⟩ | ⟨z,hz0,hzc,hz⟩ | ⟨z,hzr,hzk,hz⟩ | h | ⟨z,hz0,hzc,hzr,hz⟩)
    · simp [quotientOneValue] at hz
      simp only [Int.max_def]
      repeat' first | omega | split at hz | split
    · simp [quotientOneValue] at hz
      simp only [Int.max_def]
      repeat' first | omega | split at hz | split
    · simp [quotientOneValue] at hz
      simp only [Int.max_def]
      repeat' first | omega | split at hz | split
    · left; constructor <;> omega
    · unfold boundaryStripValue at hz
      simp only [Int.max_def] at hz ⊢
      repeat' first | omega | split at hz | split
  · rintro (⟨hm0,hm⟩ | ⟨hr2,hm⟩ | ⟨hs0,hm⟩)
    · by_cases h0 : m=0
      · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
      by_cases h1 : m=1
      · right; right; right; right
        exact ⟨s,by omega,by omega,by omega,by simp [boundaryStripValue,h1]⟩
      by_cases h2 : m=2
      · right; left
        exact ⟨0,by omega,by omega,by simp [quotientOneValue,h2]⟩
      by_cases h3 : m=3 ∧ c=1
      · right; left
        exact ⟨1,by omega,by omega,by simp [quotientOneValue,h3.1]⟩
      by_cases h4 : m=4 ∧ s=1
      · right; right; right; right
        refine ⟨0,by omega,by omega,by omega,?_⟩
        have hc1 : c=1 := by omega
        simp [boundaryStripValue,h4.1,h4.2,hc1,Int.max_def]
      · left
        have hmr : m≤r := by
          simp only [Int.max_def] at hm
          split at hm <;> omega
        refine ⟨m-1,by omega,by omega,?_⟩
        simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
        repeat' first | omega | split
    · left
      refine ⟨1,by omega,by omega,?_⟩
      simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
      repeat' first | omega | split
    · left
      refine ⟨0,by omega,by omega,?_⟩
      simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
      repeat' first | omega | split

theorem boundaryStripValue_mex (k c r s : Int) (hk : 2≤k) (hc : 0≤c ∧ c≤1) (hcase : c=0 ∨ 4≤k)
    (hs : 0≤s ∧ s≤c) (hr : s<r ∧ r<k) :
    ¬ HitsStripValue k c r s (boundaryStripValue c r s) ∧
    ∀ m : Int, 0≤m → m<boundaryStripValue c r s → HitsStripValue k c r s m := by
  have he : boundaryStripValue c r s = max (3+c+s) (r+1) := by simp [boundaryStripValue,show ¬ r≤s by omega]
  rw [he,hitsStripValue_iff k c r s _ hk hc hcase hs hr]
  constructor
  · unfold StripValueImage; simp only [Int.max_def]; split <;> omega
  · intro m hm0 hm
    exact (hitsStripValue_iff k c r s m hk hc hcase hs hr).2 (Or.inl ⟨hm0,hm⟩)


end CastleNim.Finite
