import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Alternative statement using an array of real probabilities, including zeros.
No project definitions or six-party witnesses are imported here. -/
noncomputable section
namespace Apportion
open Finset
variable {n : ℕ}
abbrev Row (n h : ℕ) := Fin n → Fin (h+1)
abbrev Table (n : ℕ) := (Fin n → ℝ) → (h : ℕ) → Row n h → ℝ
def ok (v : Fin n → ℝ) := (∀ i, 0 ≤ v i) ∧ 0 < ∑ j, v j
noncomputable def share (v : Fin n → ℝ) (h : ℕ) (i : Fin n) : ℝ := (h : ℝ) * v i / ∑ j, v j

noncomputable def chance (p : Table n) (v : Fin n → ℝ) (h : ℕ) (T : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ x : Row n h, if k ≤ (∑ i ∈ T, (x i).val) then p v h x else 0

structure Conditions (p : Table n) : Prop where
  nonneg : ∀ v, ok v → ∀ h, 0 < h → ∀ x, 0 ≤ p v h x
  norm : ∀ v, ok v → ∀ h, 0 < h → ∑ x, p v h x = 1
  seats : ∀ v, ok v → ∀ h, 0 < h → ∀ x, 0 < p v h x → ∑ i, (x i).val = h
  rounding : ∀ v, ok v → ∀ h, 0 < h → ∀ x, 0 < p v h x → ∀ i,
    ((x i).val : ℤ) = ⌊share v h i⌋ ∨ ((x i).val : ℤ) = ⌈share v h i⌉
  mean : ∀ v, ok v → ∀ h, 0 < h → ∀ i,
    (∑ x, p v h x * ((x i).val : ℝ)) = share v h i
  thresholds : ∀ v w, ok v → ok w → ∀ h, 0 < h → ∀ T : Finset (Fin n),
    (∀ i ∈ T, share v h i ≤ share w h i) → (∀ i ∉ T, share w h i ≤ share v h i) →
    ∀ k, chance p v h T k ≤ chance p w h T k

def groupOrder (p : Table n) : Prop :=
  ∀ v, ok v → ∀ h u, 0 < h → h < u → ∀ T : Finset (Fin n),
    T.card = 2 ∨ Tᶜ.card = 2 → ∀ k, chance p v h T k ≤ chance p v u T k

-- A lottery on full house-monotone paths gives these adjacent joint masses.
def adjacent (p : Table n) : Prop :=
  ∀ v, ok v → ∀ h, 0 < h → ∃ a : Row n h → Row n (h+1) → ℝ,
    (∀ x y, 0 ≤ a x y) ∧
    (∀ x, ∑ y, a x y = p v h x) ∧
    (∀ y, ∑ x, a x y = p v (h+1) y) ∧
    (∀ x y, 0 < a x y → ∀ i, (x i).val ≤ (y i).val)

def QuestionG : Prop := ∀ n : ℕ, 6 ≤ n → ¬ ∃ p : Table n, Conditions p ∧ groupOrder p
def QuestionHM : Prop := ∀ n : ℕ, 6 ≤ n → ¬ ∃ p : Table n, Conditions p ∧ adjacent p
end Apportion
