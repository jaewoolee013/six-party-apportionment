import F07
noncomputable section
namespace Checks
open F07 F07.Six Finset

def pureLaw {α : Type} (x : α) : Lottery α :=
  ⟨Unit,{()},fun _ => x,fun _ => 1,fun _ _ => zero_lt_one,by simp⟩

def one : Rule 1 := fun _ h => pureLaw (fun _ => h)

theorem single_quota {v : Votes 1} (hv : Valid v) (h : ℕ) (i : Fin 1) :
    quota v h i = h := by
  have hs : ∑ j, v j = v i := by fin_cases i; simp
  have nz := ne_of_gt hv.2
  rw [hs] at nz
  unfold quota
  rw [hs, mul_div_cancel_right₀ _ nz]

theorem oneOK : Base one ∧ Paths one := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro v _ h _ t _
    change ∑ _i : Fin 1, h = h
    simp
  · intro v hv h _ t _ i
    rw [single_quota hv]
    change Rounded h (h : ℝ)
    left
    simp
  · intro v hv h _ i
    rw [single_quota hv]
    simp [one, Lottery.E,pureLaw]
  · intro v w _ _ h _ T _ k
    exact le_rfl
  · intro v hv H hH
    exact ⟨pureLaw (fun h _ => h), fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => Nat.le_succ _⟩

-- Correct threshold and one real counterexample to the stale threshold.
def x : X := fun i => if i.val < 3 then 1 else if i.val = 3 then 199
  else if i.val = 4 then 179 else 19
def y : X := fun i => if i.val < 3 then 1 else if i.val = 3 then 200
  else if i.val = 4 then 179 else 19

theorem boundary :
    (∑ i, x i) = 400 ∧ (∑ i, y i) = 401 ∧ (∀ i, x i ≤ y i) ∧
    (∑ i ∈ S, x i) = 22 ∧ (∑ i ∈ S, y i) = 22 ∧
    x 3 + x 4 ≤ 378 ∧ ¬ y 3 + y 4 ≤ 378 ∧ y 3 + y 4 ≤ 379 := by
  rw [sum6,sum6,compSum,compSum]; decide

theorem single_not_tested : ¬ Tested ({0} : Set6) := by
  unfold Tested
  decide

theorem extended_pair_complement :
    (6 : Fin 7) ∈ ({3,4} : Finset (Fin 7))ᶜ ∧
    (6 : Fin 7) ∉ ((S.map (Fin.castLEEmb (show 6 ≤ 7 by decide)))) := by decide
end Checks
#print axioms Checks.oneOK
#print axioms Checks.boundary

namespace Checks
open F07 F07.Six Finset
-- Deleting precisely the B_{12,E} term leaves 1 < 2 on this admissible allocation.
def missing : X := fun i =>
  if i.val = 0 then 0 else if i.val < 3 then 1 else if i.val = 3 then 199
  else if i.val = 4 then 180 else 19

theorem omission :
    (∑ i, missing i) = 400 ∧
    (∀ i, Rounded (missing i) (quota v 400 i)) ∧
    rhs missing - event {1,2,4} 182 missing < small missing := by
  refine ⟨by rw [sum6]; decide, ?_, ?_⟩
  · rw [qbase]
    intro i
    fin_cases i <;> norm_num [Rounded, missing, prof]
  · unfold rhs small
    simp only [event, compSum]
    repeat rw [sum_insert (by decide)]
    simp only [sum_singleton]
    norm_num [missing, show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl, show (2 : Fin 6).val = 2 by rfl,
      show (1 : Fin 6).val = 1 by rfl]
end Checks
#print axioms Checks.omission
