import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! F-C07. Every lottery has finitely many possible outputs, arbitrary real weights.
The same allocation may be represented by more than one ticket. -/
noncomputable section
namespace F07
open Finset
structure Lottery (α : Type) where
  Ω : Type
  tickets : Finset Ω
  outcome : Ω → α
  weight : Ω → ℝ
  positive : ∀ t ∈ tickets, 0 < weight t
  normalized : ∑ t ∈ tickets, weight t = 1

noncomputable def Lottery.E {α : Type} (p : Lottery α) (f : α → ℝ) : ℝ :=
  ∑ t ∈ p.tickets, p.weight t * f (p.outcome t)

def Lottery.Sure {α : Type} (p : Lottery α) (P : α → Prop) : Prop :=
  ∀ t ∈ p.tickets, P (p.outcome t)

abbrev Votes (n : ℕ) := Fin n → ℝ
abbrev Seats (n : ℕ) := Fin n → ℕ
abbrev Rule (n : ℕ) := Votes n → ℕ → Lottery (Seats n)
variable {n : ℕ}
def Valid (v : Votes n) : Prop := (∀ i, 0 ≤ v i) ∧ 0 < ∑ i, v i
noncomputable def quota (v : Votes n) (h : ℕ) (i : Fin n) : ℝ :=
  h * v i / ∑ j, v j
def Rounded (k : ℕ) (q : ℝ) : Prop := (k : ℤ) = ⌊q⌋ ∨ (k : ℤ) = ⌈q⌉
noncomputable def event (T : Finset (Fin n)) (k : ℕ) (x : Seats n) : ℝ :=
  if k ≤ ∑ i ∈ T, x i then 1 else 0
noncomputable def tail (p : Lottery (Seats n)) (T : Finset (Fin n)) (k : ℕ) : ℝ :=
  p.E (event T k)

def Total (M : Rule n) : Prop :=
  ∀ v, Valid v → ∀ h, 0 < h → (M v h).Sure (fun x => ∑ i, x i = h)
def Q (M : Rule n) : Prop :=
  ∀ v, Valid v → ∀ h, 0 < h → (M v h).Sure (fun x => ∀ i, Rounded (x i) (quota v h i))
def EP (M : Rule n) : Prop :=
  ∀ v, Valid v → ∀ h, 0 < h → ∀ i, (M v h).E (fun x => (x i : ℝ)) = quota v h i
def Reinforces (v w : Votes n) (h : ℕ) (T : Finset (Fin n)) : Prop :=
  (∀ i ∈ T, quota v h i ≤ quota w h i) ∧
  (∀ i ∉ T, quota w h i ≤ quota v h i)
def TM (M : Rule n) : Prop :=
  ∀ v w, Valid v → Valid w → ∀ h, 0 < h → ∀ T, Reinforces v w h T →
    ∀ k, tail (M v h) T k ≤ tail (M w h) T k

def Tested (T : Finset (Fin n)) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ (T = {i,j} ∨ T = ({i,j} : Finset (Fin n))ᶜ)
def G (M : Rule n) : Prop :=
  ∀ v, Valid v → ∀ h h', 0 < h → h < h' → ∀ T, Tested T →
    ∀ k, tail (M v h) T k ≤ tail (M v h') T k
def Coupled (p q : Lottery (Seats n)) : Prop :=
  ∃ c : Lottery (Seats n × Seats n),
    (∀ f, c.E (fun z => f z.1) = p.E f) ∧
    (∀ f, c.E (fun z => f z.2) = q.E f) ∧
    c.Sure (fun z => ∀ i, z.1 i ≤ z.2 i)
def HM (M : Rule n) : Prop :=
  ∀ v, Valid v → ∀ h, 0 < h → Coupled (M v h) (M v (h+1))

def Base (M : Rule n) : Prop := Total M ∧ Q M ∧ EP M ∧ TM M
def TargetG : Prop := ∀ n : ℕ, 6 ≤ n → ¬ ∃ M : Rule n, Base M ∧ G M
def TargetHM : Prop := ∀ n : ℕ, 6 ≤ n → ¬ ∃ M : Rule n, Base M ∧ HM M
end F07
