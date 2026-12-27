import F07.Base
noncomputable section
namespace F07.Six
open Finset
variable {M : Rule 6}

theorem bridge {w : V}
    {j : I} {cap t : ℕ} {U T : Set6}
    (tgt : quota w 400 j ≤ (cap : ℝ)) (hT : T = insert j U) (hj : j ∉ U)
    (a : Ends M w t) :
    tail (M v 400) T (cap+2) ≤ tail (M w t) U 2 + loss M w U T (cap+2) t := by
  suffices le : tail (M w 400) T (cap+2) ≤ tail (M w 400) U 2 by
    unfold loss
    linarith only [le]
  apply Lottery.mono
  intro z ha
  let x := (M w 400).outcome z
  have hc : x j ≤ cap := (a.1.rounded z ha j).upper tgt
  change event T (cap+2) x ≤ event U 2 x
  unfold event
  rw [hT, sum_insert hj]
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (Nat.le_of_add_le_add_left ((Nat.add_le_add_right hc 2).trans h))).elim
  · exact zero_le_one
  · exact le_rfl

def SmallPair (U : Set6) : Prop :=
  Tested U ∧ ∀ x : X, ∑ i ∈ U, x i ≤ x 0 + x 1 + x 2

theorem pointD {U : Set6} (hp : SmallPair U) (x : X) (tot : ∑ i, x i = 410)
    (d : x 3 ≤ 205) (e : x 4 ≤ 184) (f : x 5 ≤ 20) :
    event U 2 x ≤ 409 - (x 3 : ℝ) - (x 4 : ℝ) - (x 5 : ℝ) := by
  have h := hp.2 x
  rw [sum6] at tot
  rw [event_cast, le_sub_iff_add_le,le_sub_iff_add_le,le_sub_iff_add_le]
  have b : hit 2 (∑ i ∈ U, x i) + x 5 + x 4 + x 3 ≤ 409 := by
    unfold hit; split <;> omega
  exact_mod_cast b

theorem pointE {U : Set6} (hp : SmallPair U) (x : X) (tot : ∑ i, x i = 409)
    (d : x 3 ≤ 204) (e : 184 ≤ x 4) (f : x 5 ≤ 20) :
    event U 2 x ≤ 224 - (x 3 : ℝ) - (x 5 : ℝ) := by
  have h := hp.2 x
  rw [sum6] at tot
  rw [event_cast,le_sub_iff_add_le,le_sub_iff_add_le]
  have b : hit 2 (∑ i ∈ U, x i) + x 5 + x 3 ≤ 224 := by
    unfold hit; split <;> omega
  exact_mod_cast b

theorem moveD {w : V}
    {U T : Set6} (hp : SmallPair U) (hT : T = insert 3 U) (hj : 3 ∉ U)
    (branch : Ends M w 410) (hc : quota w 400 3 = 200)
    (hd : quota w 410 3 = 205) (he : quota w 410 4 = 14719/80)
    (hf : quota w 410 5 = 1599/80) :
    tail (M v 400) T 202 ≤ 20/800 + loss M w U T 202 410 := by
  refine le_trans (bridge (U:=U) (cap:=200) (t:=410)
    (by rw [hc]; norm_num) hT hj branch) (add_le_add ?_ le_rfl)
  have key : tail (M w 410) U 2 ≤ (M w 410).E
      (fun x => 409 - (x 3 : ℝ) - (x 4 : ℝ) - (x 5 : ℝ)) := by
    apply Lottery.mono
    intro a ha
    have q := branch.2.rounded a ha
    exact pointD hp _ (branch.2.total a ha)
      ((q 3).upper (by rw [hd]; norm_num)) ((q 4).upper (by rw [he]; norm_num))
      ((q 5).upper (by rw [hf]; norm_num))
  refine le_trans key ?_
  rw [Lottery.sub,Lottery.sub,Lottery.sub,Lottery.const,
    branch.2.mean 3,branch.2.mean 4,
    branch.2.mean 5,hd,he,hf]
  norm_num

theorem moveE {w : V}
    {U T : Set6} (hp : SmallPair U) (hT : T = insert 4 U) (hj : 4 ∉ U)
    (branch : Ends M w 409) (hc : quota w 400 4 = 180)
    (hd : quota w 409 3 = 163191/800) (he : quota w 409 4 = 147240/800)
    (hf : quota w 409 5 = 15951/800) :
    tail (M v 400) T 182 ≤ 58/800 + loss M w U T 182 409 := by
  refine le_trans (bridge (U:=U) (cap:=180) (t:=409)
    (by rw [hc]; norm_num) hT hj branch) (add_le_add ?_ le_rfl)
  have key : tail (M w 409) U 2 ≤ (M w 409).E
      (fun x => 224 - (x 3 : ℝ) - (x 5 : ℝ)) := by
    apply Lottery.mono
    intro a ha
    have q := branch.2.rounded a ha
    exact pointE hp _ (branch.2.total a ha)
      ((q 3).upper (by rw [hd]; norm_num)) ((q 4).lower (by rw [he]; norm_num))
      ((q 5).upper (by rw [hf]; norm_num))
  refine le_trans key ?_
  rw [Lottery.sub,Lottery.sub,Lottery.const,
    branch.2.mean 3,branch.2.mean 5,hd,hf]
  norm_num
end F07.Six
