import F07.Inputs
noncomputable section
namespace F07.Six
open Finset

noncomputable def hit (k a : ℕ) : ℕ := if k ≤ a then 1 else 0
theorem hit_one {k a : ℕ} (h : k ≤ a) : hit k a = 1 := if_pos h
theorem event_cast (T : Set6) (k : ℕ) (x : X) :
    event T k x = (hit k (∑ i ∈ T, x i) : ℝ) := by
  simp [event,hit, apply_ite Nat.cast]

/-- Integer threshold certificate; no probability calculation here. -/
theorem cover (a b c d e f : ℕ) (tot : a+b+c+d+e+f = 400)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hf : 19 ≤ f) :
    a+b+c ≤ 1 + hit 22 (a+b+c+f) + hit 22 (a+b+c+f) +
      hit 202 (a+(b+d)) + hit 202 (a+(c+d)) + hit 202 (b+(c+d)) +
      hit 182 (a+(b+e)) + hit 182 (a+(c+e)) + hit 182 (b+(c+e)) := by
  by_cases s : a+b+c+f ≥ 22
  · have := hit_one s
    omega
  by_cases t : a+b+c ≤ 1
  · omega
  have hd : 200 ≤ d ∨ 180 ≤ e := by omega
  have hp : 2 ≤ a+b ∨ 2 ≤ a+c ∨ 2 ≤ b+c := by omega
  rcases hd with hd|he <;> rcases hp with h|h|h
  · have := hit_one (show 202 ≤ a+(b+d) by omega); omega
  · have := hit_one (show 202 ≤ a+(c+d) by omega); omega
  · have := hit_one (show 202 ≤ b+(c+d) by omega); omega
  · have := hit_one (show 182 ≤ a+(b+e) by omega); omega
  · have := hit_one (show 182 ≤ a+(c+e) by omega); omega
  · have := hit_one (show 182 ≤ b+(c+e) by omega); omega

noncomputable def small (x : X) : ℝ := (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)
noncomputable def rhs (x : X) : ℝ :=
  1 + event S 22 x + event S 22 x +
    event {0,1,3} 202 x + event {0,2,3} 202 x + event {1,2,3} 202 x +
    event {0,1,4} 182 x + event {0,2,4} 182 x + event {1,2,4} 182 x

theorem cover_real (x : X) (tot : ∑ i, x i = 400)
    (hq : ∀ i, Rounded (x i) (quota v 400 i)) : small x ≤ rhs x := by
  rw [sum6] at tot
  have a := (hq 0).upper (b:=1) (by rw [qsmall0]; norm_num)
  have b := (hq 1).upper (b:=1) (by rw [qsmall1]; norm_num)
  have c := (hq 2).upper (b:=1) (by rw [qsmall2]; norm_num)
  have f := (hq 5).lower (b:=19) (by rw [qF]; norm_num)
  have core := cover _ _ _ _ _ _ tot a b c f
  simp only [small, rhs, event_cast, compSum]
  repeat rw [sum_insert (by decide)]
  simp only [sum_singleton]
  exact_mod_cast core

variable {M : Rule 6}
theorem promised (hm : AtInput M v 400) : (M v 400).E small = 3/2 := by
  unfold small
  rw [Lottery.add,Lottery.add, hm.mean 0, hm.mean 1,
      hm.mean 2,qsmall0,qsmall1,qsmall2]
  norm_num

theorem need_mass (hb : AtInput M v 400) :
    (3:ℝ)/2 ≤ 1 + tail (M v 400) S 22 + tail (M v 400) S 22 +
    tail (M v 400) {0,1,3} 202 + tail (M v 400) {0,2,3} 202 +
    tail (M v 400) {1,2,3} 202 + tail (M v 400) {0,1,4} 182 +
    tail (M v 400) {0,2,4} 182 + tail (M v 400) {1,2,4} 182 := by
  have h : (M v 400).E small ≤ (M v 400).E rhs := by
    apply Lottery.mono
    intro t ht
    exact cover_real _ (hb.total t ht)
      (hb.rounded t ht)
  rw [promised hb] at h
  unfold rhs at h
  simp only [Lottery.add,Lottery.const] at h
  exact h

theorem next_point (x : X) (tot : ∑ i, x i = 401)
    (hq : ∀ i, Rounded (x i) (quota v 401 i)) :
    event S 22 x ≤ 380 - (x 3 : ℝ) - (x 4 : ℝ) := by
  have d := (hq 3).upper (b:=200) (by rw [qnextD]; norm_num)
  have e := (hq 4).upper (b:=180) (by rw [qnextE]; norm_num)
  rw [sum6] at tot
  rw [event_cast, compSum, le_sub_iff_add_le,le_sub_iff_add_le]
  have b : hit 22 (x 0+x 1+x 2+x 5) + x 4 + x 3 ≤ 380 := by
    unfold hit; split <;> omega
  exact_mod_cast b

theorem rest_bound (hb : AtInput M v 401) : tail (M v 401) S 22 ≤ 42/800 := by
  have l : tail (M v 401) S 22 ≤ (M v 401).E
      (fun x => 380 - (x 3 : ℝ) - (x 4 : ℝ)) := by
    apply Lottery.mono
    intro t ht
    exact next_point _ (hb.total t ht)
      (hb.rounded t ht)
  refine le_trans l ?_
  rw [Lottery.sub, Lottery.sub, Lottery.const, hb.mean 3,
    hb.mean 4,qnextD,qnextE]
  norm_num
end F07.Six
