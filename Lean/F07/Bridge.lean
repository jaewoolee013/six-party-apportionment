import F07.Witness
import F07.Reduction
import F07.Table

noncomputable section
namespace Apportion
open Finset F07
variable {α β : Type} [Fintype α]
variable {n h : ℕ}

noncomputable def mass (p : α → ℝ) (f : α → β) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) : Lottery β where
  Ω := α
  tickets := univ.filter (fun x => 0 < p x)
  weight := p
  outcome := f
  positive _ hx := (mem_filter.mp hx).2
  normalized := (sum_filter_of_ne fun x _ hx => lt_of_le_of_ne (hp x) (Ne.symm hx)).trans hs

theorem eval_mass (p : α → ℝ) (f : α → β) (hp hs) (g : β → ℝ) :
    (mass p f hp hs).E g = ∑ x, p x * g (f x) := by
  apply sum_filter_of_ne
  intro x _ hx
  exact lt_of_le_of_ne (hp x) (Ne.symm (left_ne_zero_of_mul hx))

noncomputable def readRow (x : Row n h) : Seats n := fun i => (x i).val

-- No arbitrary cutoff: nonnegative integer rows of total h live in the box.
theorem row_complete (x : Seats n) (e : ∑ i, x i = h) :
    ∃ b : Row n h, readRow b = x := by
  have le : ∀ i, x i ≤ h := by
    intro i
    rw [← e]
    exact single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact ⟨fun i => ⟨x i,Nat.lt_succ_of_le (le i)⟩,rfl⟩

noncomputable def dummy (n : ℕ) : Lottery (Seats n) :=
  ⟨Unit, {()}, fun _ _ => 0, fun _ => 1, fun _ _ => zero_lt_one, by simp⟩

variable {p : Table n}
noncomputable def asRule (c : Conditions p) : Rule n := by
  classical
  exact fun v h => if z : ok v ∧ 0 < h then
    mass (p v h) readRow (c.nonneg v z.1 h z.2) (c.norm v z.1 h z.2)
    else dummy n

theorem on_input (c : Conditions p) {v : Votes n} (hv : ok v) (hh : 0 < h) :
    asRule c v h = mass (p v h) readRow (c.nonneg v hv h hh) (c.norm v hv h hh) := by
  unfold asRule
  rw [dif_pos (And.intro hv hh)]

theorem chance_eq (c : Conditions p) {v : Votes n} (hv : ok v) (hh : 0 < h)
    (T : Finset (Fin n)) (k : ℕ) : tail (asRule c v h) T k = chance p v h T k := by
  rw [on_input c hv hh]
  unfold tail chance
  rw [eval_mass]
  apply sum_congr rfl
  intro x _
  simp only [event,readRow,mul_ite,mul_one,mul_zero]

theorem base (c : Conditions p) : Base (asRule c) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv t ht
    rw [on_input c hv ht]
    intro x hx
    exact c.seats v hv t ht x (mem_filter.mp hx).2
  · intro v hv t ht
    rw [on_input c hv ht]
    intro x hx i
    exact c.rounding v hv t ht x (mem_filter.mp hx).2 i
  · intro v hv t ht i
    rw [on_input c hv ht,eval_mass]
    exact c.mean v hv t ht i
  · intro v w hv hw t ht T hT k
    rw [chance_eq c hv ht,chance_eq c hw ht]
    exact c.thresholds v w hv hw t ht T hT.1 hT.2 k

theorem group (c : Conditions p) (g : groupOrder p) : G (asRule c) := by
  intro v hv t u ht hu T hT k
  rw [chance_eq c hv ht, chance_eq c hv (ht.trans hu)]
  apply g v hv t u ht hu T _ k
  obtain ⟨i,j,hij,e⟩ := hT
  rcases e with rfl|rfl
  · exact Or.inl (card_pair hij)
  · right
    rw [compl_compl]
    exact card_pair hij

theorem house (c : Conditions p) (hh : adjacent p) : HM (asRule c) := by
  intro v hv t ht
  rw [on_input c hv ht,on_input c hv (Nat.succ_pos _)]
  obtain ⟨a,ha,row,col,inc⟩ := hh v hv t ht
  let μ : Row n t × Row n (t+1) → ℝ := fun z => a z.1 z.2
  have pos : ∀ z, 0 ≤ μ z := fun z => ha z.1 z.2
  have norm : ∑ z, μ z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [μ,row,c.norm v hv t ht]
  let f := fun z : Row n t × Row n (t+1) => (readRow z.1,readRow z.2)
  refine ⟨mass μ f pos norm,?_,?_,?_⟩
  · intro g
    rw [eval_mass,eval_mass,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    simp only [μ,f, ← Finset.sum_mul, row]
  · intro g
    rw [eval_mass,eval_mass,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro y _
    simp only [μ,f, ← Finset.sum_mul, col]
  · intro z hz i
    exact inc z.1 z.2 (mem_filter.mp hz).2 i
end Apportion
