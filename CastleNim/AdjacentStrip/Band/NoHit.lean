import CastleNim.AdjacentStrip.Band.Value
namespace CastleNim.AdjacentStrip.Band
open CastleNim.AdjacentStrip.Periodic
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def ridgeBandOffset (q p n : Int) : Int :=
  if q-1≤p ∧ q+n≤7 then earlyRidgeOffset (p+n+4) q p
  else p+n+n%2+(if p≤4 ∧ n≤2 then 2 else 0)

private theorem ridge_bounds (q p n : Int) (hq : 4≤q) (hp : 2≤p) (hn : 1≤n) (hn4 : n≤4) :
    6≤ridgeBandOffset q p n ∧ p+n≤ridgeBandOffset q p n ∧ (5≤q ∧ 4≤p → 7≤ridgeBandOffset q p n) := by
  unfold ridgeBandOffset earlyRidgeOffset
  try simp (disch := omega) only [ite_eq_left,ite_eq_right]
  repeat' first | omega | split

private theorem ridgeBandOffset_ne_prev (q p n : Int) (hq : 5≤q) (hp : 3≤p) (hn : 1≤n) (hn3 : n≤3) :
    ridgeBandOffset (q-1) (p-1) (n+1) ≠ ridgeBandOffset q p n := by
  unfold ridgeBandOffset earlyRidgeOffset
  try simp (disch := omega) only [ite_eq_left,ite_eq_right]
  repeat' first | omega | split

-- All ordinary cases are affine, and ridge bounds replace its internal formula.
def ValueCases (q p h n m : Int) : Prop :=
  (p=0 ∧ m=0) ∨
  (1≤p ∧ 5<n ∧ m=n-5) ∨
  (1≤p ∧ n≤5 ∧ (h≤5 ∨ p=1 ∧ 3≤q) ∧ m=n) ∨
  (1≤p ∧ n≤5 ∧ 6≤h ∧ m=h+n-5 ∧ ((q≤3 ∧ q-1≤p) ∨ (2≤p ∧ (h≠6 ∨ 5≤n) ∧ (p≠2 ∨ 5≤n)))) ∨
  (4≤q ∧ p=2 ∧ 7≤h ∧ n≤4 ∧ m=max (h+n-5) 6) ∨
  (4≤q ∧ 2≤p ∧ h=6 ∧ n≤4 ∧ 6≤m ∧ p+n≤m ∧ (5≤q ∧ 4≤p → 7≤m) ∧ m=ridgeBandOffset q p n)

private theorem valueCases_bandOffset (q p h n : Int) (hq : 2≤q) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) :
    ValueCases q p h n (bandOffset q p h n) := by
  by_cases hr : 4≤q ∧ 2≤p ∧ h=6 ∧ n≤4
  · have H := ridge_bounds q p n hr.1 hr.2.1 hn hr.2.2.2
    have E : bandOffset q p h n = ridgeBandOffset q p n := by
      rw [hr.2.2.1]
      unfold bandOffset bandOffsetWithStep ridgeBandOffset Periodic.bandOffset
      rw [ite_eq_right (by omega : ¬(q≤3 ∧ q-1≤p))]
      by_cases H : q-1≤p ∧ q+n≤7
      · rw [ite_eq_left (by omega : 4≤q ∧ q-1≤p ∧ (6:Int)=6 ∧ q+n≤7),ite_eq_left H]
        congr 1 <;> omega
      · rw [ite_eq_right (by omega : ¬(4≤q ∧ q-1≤p ∧ (6:Int)=6 ∧ q+n≤7)),ite_eq_right H]
        simp (disch := omega) only [ite_eq_left,ite_eq_right,true_and]
    rw [E]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,H.1,H.2.1,H.2.2,rfl⟩))))
  · unfold ValueCases bandOffset bandOffsetWithStep
    by_cases hb : q≤3 ∧ q-1≤p
    · rw [ite_eq_left hb]
      unfold stripBaseOffset
      by_cases hf : 5<n
      · rw [ite_eq_right (by omega : ¬n≤5)]
        exact Or.inr (Or.inl ⟨by omega,hf,rfl⟩)
      · rw [ite_eq_left (by omega : n≤5)]
        by_cases hs : h≤5
        · rw [show max h 5=5 by omega]
          exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,Or.inl hs,by omega⟩))
        · rw [show max h 5=h by omega]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,Or.inl hb⟩)))
    · rw [ite_eq_right hb,ite_eq_right (by omega : ¬(4≤q ∧ q-1≤p ∧ h=6 ∧ q+n≤7))]
      unfold Periodic.bandOffset
      by_cases hz : p=0
      · rw [ite_eq_left hz]
        exact Or.inl ⟨hz,rfl⟩
      · rw [ite_eq_right hz]
        by_cases hf : 5<n
        · rw [ite_eq_left hf]
          exact Or.inr (Or.inl ⟨by omega,hf,rfl⟩)
        · rw [ite_eq_right hf]
          by_cases hs : p=1 ∨ h≤5
          · rw [ite_eq_left hs]
            exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl⟩))
          · rw [ite_eq_right hs,ite_eq_right (by omega : ¬(h=6 ∧ n≤4))]
            by_cases hc : p=2 ∧ n≤4
            · rw [ite_eq_left hc]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hc.1,by omega,hc.2,by omega⟩))))
            · rw [ite_eq_right hc]
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by omega,by omega,by omega⟩⟩)))

private theorem wrap_left_value_separation (q h n j m : Int) (hq : 3≤q) (hh : 2≤h) (hn : 2≤n) (hj : 2≤j) (hjh : j≤h)
    (A : ValueCases q 0 h n m) (B : ValueCases (q-1) (j-1) (h+n-j) 1 m) : False := by
  unfold ValueCases at A B
  rcases A with A|A|A|A|A|A <;> rcases B with B|B|B|B|B|B <;> try omega

private theorem left_value_separation (q p h n j m : Int) (hq : 3≤q) (hp : 1≤p) (hh : 2≤h) (hn : 1≤n) (hj : 2≤j) (hjh : j≤h)
    (A : ValueCases q p h n m) (B : ValueCases (q-1) (p-1) j (n+h+1-j) m) : False := by
  unfold ValueCases at A B
  rcases A with A|A|A|A|A|A <;> rcases B with B|B|B|B|B|B <;> try omega
  all_goals
    have hx : j=6 := by omega
    rw [hx] at B
    have H := ridgeBandOffset_ne_prev q p n (by omega) (by omega) hn (by omega)
    rcases A with ⟨_,_,_,_,_,_,_,ha⟩
    rcases B with ⟨_,_,_,_,_,_,_,hb⟩
    apply H
    have heq : n+h+1-6=n+1 := by omega
    rw [heq] at hb
    exact hb.symm.trans ha

private theorem right_backward_value_separation (q p h n y m : Int) (hq : 3≤q) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) (hy : 0≤y) (hyU : y<p)
    (A : ValueCases q p h n m) (B : ValueCases (q-1) y (p+h-1-y) (n+1) m) : False := by
  unfold ValueCases at A B
  rcases A with A|A|A|A|A|A <;> rcases B with B|B|B|B|B|B <;> try omega
  all_goals
    have hx : y=p-1 := by omega
    rw [hx] at B
    have H := ridgeBandOffset_ne_prev q p n (by omega) (by omega) hn (by omega)
    rcases A with ⟨_,_,_,_,_,_,_,ha⟩
    rcases B with ⟨_,_,_,_,_,_,_,hb⟩
    apply H
    simpa using hb.symm.trans ha

private theorem right_forward_value_separation (q p h n e m : Int) (hq : 3≤q) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) (he : 1≤e) (heU : e<n)
    (A : ValueCases q p h n m) (B : ValueCases (q-1) (p+h-1) (n+1-e) e m) : False := by
  unfold ValueCases at A B
  rcases A with A|A|A|A|A|A <;> rcases B with B|B|B|B|B|B <;> try omega



private theorem noHit_left_wrap (q h n j : Int) (hq : 3≤q) (hh : 2≤h) (hn : 2≤n) (hj : 2≤j) (hjh : j≤h) :
    bandOffset (q-1) (j-1) (h+n-j) 1 ≠ bandOffset q 0 h n := by
  intro eq
  have A := valueCases_bandOffset q 0 h n (by omega) (by omega) (by omega) (by omega)
  have B := valueCases_bandOffset (q-1) (j-1) (h+n-j) 1 (by omega) (by omega) (by omega) (by omega)
  rw [eq] at B
  exact wrap_left_value_separation q h n j _ hq hh hn hj hjh A B

private theorem noHit_left (q p h n j : Int) (hq : 3≤q) (hp : 1≤p) (hh : 2≤h) (hn : 1≤n) (hj : 2≤j) (hjh : j≤h) :
    bandOffset (q-1) (p-1) j (n+h+1-j) ≠ bandOffset q p h n := by
  intro eq
  have A := valueCases_bandOffset q p h n (by omega) (by omega) (by omega) (by omega)
  have B := valueCases_bandOffset (q-1) (p-1) j (n+h+1-j) (by omega) (by omega) (by omega) (by omega)
  rw [eq] at B
  exact left_value_separation q p h n j _ hq hp hh hn hj hjh A B

private theorem noHit_right_backward (q p h n y : Int) (hq : 3≤q) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) (hy : 0≤y) (hyU : y<p) :
    bandOffset (q-1) y (p+h-1-y) (n+1) ≠ bandOffset q p h n := by
  intro eq
  have A := valueCases_bandOffset q p h n (by omega) (by omega) (by omega) (by omega)
  have B := valueCases_bandOffset (q-1) y (p+h-1-y) (n+1) (by omega) (by omega) (by omega) (by omega)
  rw [eq] at B
  exact right_backward_value_separation q p h n y _ hq hp hh hn hy hyU A B

private theorem noHit_right_forward (q p h n e : Int) (hq : 3≤q) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) (he : 1≤e) (heU : e<n) :
    bandOffset (q-1) (p+h-1) (n+1-e) e ≠ bandOffset q p h n := by
  intro eq
  have A := valueCases_bandOffset q p h n (by omega) (by omega) (by omega) (by omega)
  have B := valueCases_bandOffset (q-1) (p+h-1) (n+1-e) e (by omega) (by omega) (by omega) (by omega)
  rw [eq] at B
  exact right_forward_value_separation q p h n e _ hq hp hh hn he heU A B

theorem noHit (k q : Int) (hq : 3≤q) : NoHit k q := by
  intro a b x y hv he
  unfold IsValidChord at hv
  unfold IsChordMove at he
  rw [orderedChordOffset_eq_bandOffset,orderedChordOffset_eq_bandOffset]
  rcases he with ⟨ha,rfl,hy,hy'⟩ | ⟨rfl,hx,hx',rfl⟩ | ⟨hx,hx',rfl⟩ | ⟨rfl,hy,hy'⟩
  · have H := noHit_left q a (b-a) (k+2-b) (y-(a-1)) hq ha (by omega) (by omega) (by omega) (by omega)
    rw [show k+2-b+(b-a)+1-(y-(a-1))=k+2-y by omega] at H
    exact H
  · have H := noHit_left_wrap q b (k+2-b) (x+1) hq (by omega) (by omega) (by omega) (by omega)
    rw [show x+1-1=x by omega, show b+(k+2-b)-(x+1)=k+1-x by omega] at H
    rw [show k+2-(k+1)=1 by omega,show b-0=b by omega]
    exact H
  · have H := noHit_right_backward q a (b-a) (k+2-b) x hq (by omega) (by omega) (by omega) hx hx'
    rw [show a+(b-a)-1-x=b-1-x by omega,show k+2-b+1=k+2-(b-1) by omega] at H
    exact H
  · have H := noHit_right_forward q a (b-a) (k+2-b) (k+2-y) hq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show a+(b-a)-1=b-1 by omega,show k+2-b+1-(k+2-y)=y-(b-1) by omega] at H
    exact H

end CastleNim.AdjacentStrip.Band
