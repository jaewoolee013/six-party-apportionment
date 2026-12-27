import F07.Basic
noncomputable section
namespace F07.Six
open Finset
abbrev I := Fin 6
abbrev X := Seats 6
abbrev V := Votes 6
abbrev Set6 := Finset I

theorem sum6 {A : Type} [AddCommMonoid A] (x : I → A) :
    ∑ i, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

noncomputable def prof (a b c d e f : ℝ) : V := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
  else if i.val = 3 then d else if i.val = 4 then e else f
noncomputable def v := prof 1 1 1 399 359 39
noncomputable def S : Set6 := ({3,4} : Set6)ᶜ

theorem psum (a b c d e f : ℝ) :
    ∑ i, prof a b c d e f i = a + b + c + d + e + f := by
  rw [sum6]; rfl

theorem valid : Valid v := by
  constructor
  · intro i; fin_cases i <;> norm_num [v,prof]
  · norm_num [v, psum]

theorem qbase : quota v 400 = prof (1/2) (1/2) (1/2) (399/2) (359/2) (39/2) := by
  funext i
  simp only [quota,v,psum]
  fin_cases i <;> norm_num [prof]

theorem qnextD : quota v 401 3 = 159999/800 := by
  simp only [quota,v,psum]
  rw [show prof 1 1 1 399 359 39 3 = 399 by rfl]; norm_num
theorem qnextE : quota v 401 4 = 143959/800 := by
  simp only [quota,v,psum]
  rw [show prof 1 1 1 399 359 39 4 = 359 by rfl]; norm_num
theorem qsmall0 : quota v 400 0 = 1/2 := by rw [qbase]; rfl
theorem qsmall1 : quota v 400 1 = 1/2 := by rw [qbase]; rfl
theorem qsmall2 : quota v 400 2 = 1/2 := by rw [qbase]; rfl
theorem qD : quota v 400 3 = 399/2 := by rw [qbase]; rfl
theorem qE : quota v 400 4 = 359/2 := by rw [qbase]; rfl
theorem qF : quota v 400 5 = 39/2 := by rw [qbase]; rfl

theorem compSum (x : X) : ∑ i ∈ S, x i = x 0 + x 1 + x 2 + x 5 := by
  rw [show S = {0,1,2,5} by decide]
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp only [add_assoc]

theorem compTest : Tested S := ⟨3,4,by decide,Or.inr rfl⟩
end F07.Six

namespace F07.Six
open Finset

/-- Conditions on one outcome law. -/
structure AtInput (M : Rule 6) (w : V) (h : ℕ) : Prop where
  total : (M w h).Sure (fun x => ∑ i, x i = h)
  rounded : (M w h).Sure (fun x => ∀ i, Rounded (x i) (quota w h i))
  mean : ∀ i, (M w h).E (fun x => (x i : ℝ)) = quota w h i

/-- Q, EP and total seats alone at both endpoints, with no tail order. -/
def Ends (M : Rule 6) (w : V) (t : ℕ) : Prop :=
  AtInput M w 400 ∧ AtInput M w t

/-- Signed changes (old probability minus new probability). -/
noncomputable def loss (M : Rule 6) (w : V) (U T : Set6) (k t : ℕ) : ℝ :=
  (tail (M v 400) T k - tail (M w 400) T k) +
  (tail (M w 400) U 2 - tail (M w t) U 2)

/-- Two inputs, a single TM comparison and one comparison across houses. -/
structure Arm (M : Rule 6) (w : V) (U T : Set6) (k t : ℕ) : Prop where
  first : AtInput M w 400
  last : AtInput M w t
  tm : tail (M v 400) T k ≤ tail (M w 400) T k
  g : tail (M w 400) U 2 ≤ tail (M w t) U 2

/-- No properties at any other inputs are required. -/
structure Fourteen (M : Rule 6) : Prop where
  first : AtInput M v 400
  next : AtInput M v 401
  across : tail (M v 400) S 22 ≤ tail (M v 401) S 22
  d01 : Arm M (prof 1 1 0 400 359 39) {0,1} {0,1,3} 202 410
  d02 : Arm M (prof 1 0 1 400 359 39) {0,2} {0,2,3} 202 410
  d12 : Arm M (prof 0 1 1 400 359 39) {1,2} {1,2,3} 202 410
  e01 : Arm M (prof 1 1 0 399 360 39) {0,1} {0,1,4} 182 409
  e02 : Arm M (prof 1 0 1 399 360 39) {0,2} {0,2,4} 182 409
  e12 : Arm M (prof 0 1 1 399 360 39) {1,2} {1,2,4} 182 409

/-- No comparisons at all, for the quantitative version. -/
structure Laws (M : Rule 6) : Prop where
  first : AtInput M v 400
  next : AtInput M v 401
  d01 : Ends M (prof 1 1 0 400 359 39) 410
  d02 : Ends M (prof 1 0 1 400 359 39) 410
  d12 : Ends M (prof 0 1 1 400 359 39) 410
  e01 : Ends M (prof 1 1 0 399 360 39) 409
  e02 : Ends M (prof 1 0 1 399 360 39) 409
  e12 : Ends M (prof 0 1 1 399 360 39) 409

noncomputable def weightedLoss (M : Rule 6) : ℝ :=
  2 * (tail (M v 400) S 22 - tail (M v 401) S 22) +
  loss M (prof 1 1 0 400 359 39) {0,1} {0,1,3} 202 410 +
  loss M (prof 1 0 1 400 359 39) {0,2} {0,2,3} 202 410 +
  loss M (prof 0 1 1 400 359 39) {1,2} {1,2,3} 202 410 +
  loss M (prof 1 1 0 399 360 39) {0,1} {0,1,4} 182 409 +
  loss M (prof 1 0 1 399 360 39) {0,2} {0,2,4} 182 409 +
  loss M (prof 0 1 1 399 360 39) {1,2} {1,2,4} 182 409

variable {M : Rule 6}
theorem Arm.nonpos {w : V} {U T : Set6} {k t : ℕ} (a : Arm M w U T k t) :
    loss M w U T k t ≤ 0 :=
  add_nonpos (sub_nonpos.mpr a.tm) (sub_nonpos.mpr a.g)

theorem Fourteen.laws (a : Fourteen M) : Laws M :=
  ⟨a.first, a.next, ⟨a.d01.first,a.d01.last⟩, ⟨a.d02.first,a.d02.last⟩,
   ⟨a.d12.first,a.d12.last⟩, ⟨a.e01.first,a.e01.last⟩,
   ⟨a.e02.first,a.e02.last⟩, ⟨a.e12.first,a.e12.last⟩⟩

theorem at_input (b : Base M) {w : V} (hw : Valid w) {h : ℕ} (hh : 0 < h) :
    AtInput M w h :=
  ⟨b.1 w hw h hh, b.2.1 w hw h hh, b.2.2.1 w hw h hh⟩

theorem arm (b : Base M) (g : G M) {w : V} {U T : Set6} {k t : ℕ}
    (hw : Valid w) (hp : Tested U) (ht : 400 < t) (hr : Reinforces v w 400 T) :
    Arm M w U T k t :=
  ⟨at_input b hw (by decide), at_input b hw (by omega),
    b.2.2.2 v w valid hw 400 (by decide) T hr k,
    g w hw 400 t (by decide) ht U hp 2⟩
end F07.Six
