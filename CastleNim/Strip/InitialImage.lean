import CastleNim.Strip.Initial

namespace CastleNim.Strip.Initial

open Block

/-- Exact candidate image of the initial strip layer for k >= 5. -/
def InitialImage (k r s m : Int) : Prop :=
  (0 ≤ m ∧ m < value r s) ∨
  (s ≤ 1 ∧ 2 ≤ r ∧ m = k+2) ∨
  (s = 0 ∧ m = k+3) ∨
  (5 ≤ s ∧ s+1 ≤ m ∧ m ≤ max r 9)

/-- Membership of all legal successors, including successors above the cap. -/
theorem initial_image_upper (k r s w z t h : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm : IsBlockMove k 2 3 r s w z t h) :
    InitialImage k r s (blockValue k w z t h) := by
  have ht := hm.2.2.1
  have hh := hm.2.2.2.1
  rcases move_values k r s w z t h hm with ⟨hz,hsh,he⟩ | ⟨hrt,he⟩ | he | ⟨htr,he⟩
  · rw [he]
    unfold CastleNim.Block.IsBlockShift at hsh
    rcases hz with rfl | rfl | rfl <;>
      simp only [InitialImage, value, quotientOneValue, Int.reduceEq, ite_true, ite_false] <;>
      (repeat' first | omega | split)
  · rw [he]
    simp only [InitialImage, value, quotientOneValue, Int.reduceEq, ite_true, ite_false]
    repeat' first | omega | split
  · rw [he]
    unfold InitialImage value
    repeat' first | omega | split
  · rw [he, boundary_block_value k s t hk (by omega) ht]
    unfold InitialImage value
    repeat' first | omega | split

/-- Every value in the full image has a witness at the original cap. -/
theorem initial_image_witness (k r s m : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm : InitialImage k r s m) :
    ∃ w z t h, IsBlockMove k 2 3 r s w z t h ∧
      LexLE w t 3 (max s 2) ∧ LexLE z h 3 (max s 2) ∧
      blockValue k w z t h = m := by
  rcases hm with ⟨hm0,hmF⟩ | ⟨hs1,hr2,hv⟩ | ⟨hs0,hv⟩ | ⟨hs5,hm1,hm2⟩
  · apply (mex_with_height_bound k r s hk hs hrs hrk).2 m hm0
    rw [boundary_block_value k r s hk (by omega) (by omega), ite_eq_left hrs]
    exact hmF
  · refine ⟨1,2,r,1,?_,?_,?_,?_⟩ <;>
      first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    rw [blockValue_quotientOne k 2 r 1 (by omega)]
    simp [quotientOneValue, show r ≠ 0 by omega, show 1 < r by omega] <;> omega
  · refine ⟨1,2,r,0,?_,?_,?_,?_⟩ <;>
      first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    rw [blockValue_quotientOne k 2 r 0 (by omega)]
    simp [quotientOneValue, show r ≠ 0 by omega, show 0 < r by omega] <;> omega
  · by_cases hmr : m ≤ r
    · refine ⟨1,2,r,m-1,?_,?_,?_,?_⟩ <;>
        first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_quotientOne k 2 r (m-1) (by omega)]
      simp [quotientOneValue, show r ≠ 0 by omega,
        show ¬ m-1 ≤ 1 by omega, show m-1 < r by omega] <;> omega
    · refine ⟨3,2,m-5,s,?_,?_,?_,?_⟩ <;>
        first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      change blockValue k 2 3 s (m-5) = m
      rw [boundary_block_value k s (m-5) hk (by omega) (by omega), ite_eq_left (by omega)]
      unfold value
      rw [ite_eq_left (show m-5 ≤ 4 by omega), Int.max_eq_left (show s+1 ≤ m-5+5 by omega)]
      omega

theorem initial_image_iff (k r s m : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    (∃ w z t h, IsBlockMove k 2 3 r s w z t h ∧ blockValue k w z t h = m) ↔
      InitialImage k r s m := by
  constructor
  · rintro ⟨w,z,t,h,hm,he⟩
    rw [← he]
    exact initial_image_upper k r s w z t h hk hs hrs hrk hm
  · intro hm
    obtain ⟨w,z,t,h,hmv,_,_,he⟩ := initial_image_witness k r s m hk hs hrs hrk hm
    exact ⟨w,z,t,h,hmv,he⟩

theorem initial_image_bounded_iff (k r s m : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    (∃ w z t h, IsBlockMove k 2 3 r s w z t h ∧
      LexLE w t 3 (max s 2) ∧ LexLE z h 3 (max s 2) ∧
      blockValue k w z t h = m) ↔ InitialImage k r s m := by
  constructor
  · rintro ⟨w,z,t,h,hm,_,_,he⟩
    rw [← he]
    exact initial_image_upper k r s w z t h hk hs hrs hrk hm
  · exact initial_image_witness k r s m hk hs hrs hrk

end CastleNim.Strip.Initial
