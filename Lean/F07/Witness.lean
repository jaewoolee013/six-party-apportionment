import F07.Transfers
noncomputable section
namespace F07.Six
open Finset
variable {M : Rule 6}

theorem pair01 : SmallPair {0,1} := by
  refine ⟨⟨0,1,by decide,Or.inl rfl⟩,?_⟩
  intro x; rw [sum_pair (by decide)]; omega

theorem pair02 : SmallPair {0,2} := by
  refine ⟨⟨0,2,by decide,Or.inl rfl⟩,?_⟩
  intro x; rw [sum_pair (by decide)]; omega

theorem pair12 : SmallPair {1,2} := by
  refine ⟨⟨1,2,by decide,Or.inl rfl⟩,?_⟩
  intro x; rw [sum_pair (by decide)]; omega


-- Each profile is checked separately, including unchanged voters.
theorem extract (hb : Base M) (hg : G M) : Fourteen M := by
  refine ⟨at_input hb valid (by decide), at_input hb valid (by decide),
    hg v valid 400 401 (by decide) (by decide) S compTest 22, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine arm hb hg ?_ pair01.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine arm hb hg ?_ pair02.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine arm hb hg ?_ pair12.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine arm hb hg ?_ pair01.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine arm hb hg ?_ pair02.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine arm hb hg ?_ pair12.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide

theorem boundD01 (h : Laws M) :
    tail (M v 400) {0,1,3} 202 ≤ 20/800 +
      loss M (prof 1 1 0 400 359 39) {0,1} {0,1,3} 202 410 := by
  apply moveD pair01 (by decide) (by decide) h.d01
  all_goals
    simp only [quota,psum]
    norm_num [prof, show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl]

theorem boundD02 (h : Laws M) :
    tail (M v 400) {0,2,3} 202 ≤ 20/800 +
      loss M (prof 1 0 1 400 359 39) {0,2} {0,2,3} 202 410 := by
  apply moveD pair02 (by decide) (by decide) h.d02
  all_goals
    simp only [quota,psum]
    norm_num [prof, show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl]

theorem boundD12 (h : Laws M) :
    tail (M v 400) {1,2,3} 202 ≤ 20/800 +
      loss M (prof 0 1 1 400 359 39) {1,2} {1,2,3} 202 410 := by
  apply moveD pair12 (by decide) (by decide) h.d12
  all_goals
    simp only [quota,psum]
    norm_num [prof, show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl]

theorem boundE01 (h : Laws M) :
    tail (M v 400) {0,1,4} 182 ≤ 58/800 +
      loss M (prof 1 1 0 399 360 39) {0,1} {0,1,4} 182 409 := by
  apply moveE pair01 (by decide) (by decide) h.e01
  all_goals
    simp only [quota,psum]
    norm_num [prof, show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl]

theorem boundE02 (h : Laws M) :
    tail (M v 400) {0,2,4} 182 ≤ 58/800 +
      loss M (prof 1 0 1 399 360 39) {0,2} {0,2,4} 182 409 := by
  apply moveE pair02 (by decide) (by decide) h.e02
  all_goals
    simp only [quota,psum]
    norm_num [prof, show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl]

theorem boundE12 (h : Laws M) :
    tail (M v 400) {1,2,4} 182 ≤ 58/800 +
      loss M (prof 0 1 1 399 360 39) {1,2} {1,2,4} 182 409 := by
  apply moveE pair12 (by decide) (by decide) h.e12
  all_goals
    simp only [quota,psum]
    norm_num [prof, show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl]

/-- Quantitative certificate. No threshold or house monotonicity is assumed. -/
theorem weighted_gap (z : Laws M) : (82 : ℝ)/800 ≤ weightedLoss M := by
  unfold weightedLoss
  linarith only [need_mass z.first, rest_bound z.next,
    boundD01 z, boundD02 z, boundD12 z,
    boundE01 z, boundE02 z, boundE12 z]

theorem finite_impossible (z : Fourteen M) : False := by
  have h : weightedLoss M ≤ 0 := by
    unfold weightedLoss
    linarith only [z.across, z.d01.nonpos, z.d02.nonpos, z.d12.nonpos,
      z.e01.nonpos, z.e02.nonpos, z.e12.nonpos]
  have neg := (weighted_gap z.laws).trans h
  norm_num at neg

theorem six_impossible (hb : Base M) (hg : G M) : False :=
  finite_impossible (extract hb hg)
end F07.Six
