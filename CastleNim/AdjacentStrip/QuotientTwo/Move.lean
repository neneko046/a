import CastleNim.Block.Mex
import CastleNim.AdjacentStrip.QuotientTwo.Value

namespace CastleNim.AdjacentStrip.QuotientTwo
open Block

theorem move_values (k r s w z t h : Int)
    (hm : blockMove k 2 3 r s w z t h) :
    ((z=2 ∨ z=3 ∨ z=4) ∧ CastleNim.Block.IsBlockShift 3 s z h ∧
      blockValue k w z t h = candidateQuotientOne k z r h) ∨
    (r ≤ t ∧ blockValue k w z t h = candidateQuotientOne k 2 t s) ∨
    blockValue k w z t h = 0 ∨
    (t < r ∧ blockValue k w z t h = blockValue k 2 3 s t) := by
  obtain ⟨_,_,_,_,hm⟩ := hm
  rcases hm with ⟨hw,ht,hsh⟩ | ⟨hz,hh,hsh⟩
  · subst w; subst t
    have hz' : z=2 ∨ z=3 ∨ z=4 := by unfold CastleNim.Block.IsBlockShift at hsh; omega
    exact Or.inl ⟨hz',hsh,blockValue_quotientOne k z r h (by omega)⟩
  · subst z; subst h
    unfold CastleNim.Block.IsBlockShift at hsh
    rcases hsh with ⟨hw,hrt⟩ | hw | ⟨hw,htr⟩
    · subst w; exact Or.inr (Or.inl ⟨hrt,blockValue_quotientOne k 2 t s (by omega)⟩)
    · subst w; exact Or.inr (Or.inr (Or.inl rfl))
    · subst w; exact Or.inr (Or.inr (Or.inr ⟨htr,rfl⟩))

theorem no_hit (k r s w z t h : Int) (hk : 2 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm : blockMove k 2 3 r s w z t h) :
    blockValue k w z t h ≠ blockValue k 2 3 r s := by
  rw [block_value k r s hk (by omega) (by omega)]
  have ht := hm.2.2.1
  have hh := hm.2.2.2.1
  rcases move_values k r s w z t h hm with ⟨hz,hsh,he⟩ | ⟨hrt,he⟩ | he | ⟨htr,he⟩
  · rw [he]; unfold CastleNim.Block.IsBlockShift at hsh
    rcases hz with rfl | rfl | rfl <;> by_cases hk4 : k ≤ 4 <;>
      simp [candidateQuotientOne, value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he]; by_cases hk4 : k ≤ 4 <;>
      simp [candidateQuotientOne, value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he]; by_cases hk4 : k ≤ 4 <;>
      simp [value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he, block_value k s t hk (by omega) ht]
    by_cases hk4 : k ≤ 4 <;>
      simp [value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)

theorem low_witness (k r s cap m : Int) (hs : 0 ≤ s)
    (hrs : s < r) (hrk : r < k) (hsc : s ≤ cap)
    (hck : cap < k) (hm0 : 0 ≤ m) (hm4 : m ≤ 4)
    (hmc : m ≤ cap+2) (hfour : m=4 → 4 ≤ k) :
    ∃ w z t h, blockMove k 2 3 r s w z t h ∧
      lexLE w t 3 cap ∧ lexLE z h 3 cap ∧ blockValue k w z t h = m := by
  by_cases hz : m=0
  · refine ⟨2,2,0,s,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
    change (0:Int)=m; omega
  by_cases ho : m=1
  · refine ⟨3,2,s,s,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
    change blockValue k 2 3 s s=m
    simp [blockValue, orderedBlockValue, quotientParity, ho]
  · refine ⟨1,3,r,m-2,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
    rw [blockValue_quotientOne k 3 r (m-2) (by omega)]
    simp [candidateQuotientOne]
    repeat' first | omega | split

end CastleNim.AdjacentStrip.QuotientTwo
