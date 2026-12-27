import F07.Spec
noncomputable section
namespace F07
open Finset
namespace Lottery
variable {α β : Type} (p : Lottery α)
noncomputable def map (f : α → β) : Lottery β :=
  ⟨p.Ω,p.tickets,fun t => f (p.outcome t),p.weight,p.positive,p.normalized⟩
theorem mono {f g : α → ℝ} (h : p.Sure (fun x => f x ≤ g x)) : p.E f ≤ p.E g :=
  Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (p.positive t ht).le
theorem same {f g : α → ℝ} (h : p.Sure (fun x => f x = g x)) : p.E f = p.E g :=
  Finset.sum_congr rfl fun t ht => congrArg (fun v => p.weight t * v) (h t ht)
theorem add (f g : α → ℝ) : p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]
theorem sub (f g : α → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]
theorem const (r : ℝ) : p.E (fun _ => r) = r := by
  simp only [E, ← Finset.sum_mul, p.normalized, one_mul]
end Lottery

theorem Rounded.close {k : ℕ} {r : ℝ} (hr : Rounded k r) :
    (k : ℝ) < r + 1 ∧ r < (k : ℝ) + 1 := by
  rcases hr with h|h
  · have e : (k : ℝ) = (⌊r⌋ : ℝ) := by exact_mod_cast h
    rw [e]
    exact ⟨lt_of_le_of_lt (Int.floor_le r) (lt_add_one r), Int.lt_floor_add_one r⟩
  · have e : (k : ℝ) = (⌈r⌉ : ℝ) := by exact_mod_cast h
    rw [e]
    exact ⟨Int.ceil_lt_add_one r, lt_of_le_of_lt (Int.le_ceil r) (lt_add_one _)⟩

theorem Rounded.upper {k b : ℕ} {r : ℝ} (h : Rounded k r) (e : r ≤ (b : ℝ)) : k ≤ b := by
  have : (k : ℝ) < (b : ℝ) + 1 := lt_of_lt_of_le h.close.1 (by linarith)
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

theorem Rounded.lower {k b : ℕ} {r : ℝ} (h : Rounded k r) (e : (b : ℝ) ≤ r) : b ≤ k := by
  have : (b : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt e h.close.2
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

variable {n : ℕ}
theorem step {p q : Lottery (Seats n)} (hp : Coupled p q)
    (T : Finset (Fin n)) (k : ℕ) : tail p T k ≤ tail q T k := by
  obtain ⟨c,hf,hg,hc⟩ := hp
  unfold tail
  rw [← hf, ← hg]
  apply Lottery.mono
  intro t ht
  have hsum := Finset.sum_le_sum (s := T) (fun i _ => hc t ht i)
  change event T k (c.outcome t).1 ≤ event T k (c.outcome t).2
  unfold event
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (h.trans hsum)).elim
  · exact zero_le_one
  · exact le_rfl

theorem hm_all {M : Rule n} (hm : HM M) (v : Votes n) (hv : Valid v)
    (h u : ℕ) (hh : 0 < h) (hu : h ≤ u) (T : Finset (Fin n)) (k : ℕ) :
    tail (M v h) T k ≤ tail (M v u) T k := by
  induction u, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ t e ih => exact le_trans ih (step (hm v hv t (hh.trans_le e)) T k)

theorem hm_g {M : Rule n} (hm : HM M) : G M :=
  fun v hv h u hh hu T _ k => hm_all hm v hv h u hh hu.le T k
end F07

namespace F07
/-- The one-coordinate estimate in §1. Also applies to negative integer targets. -/
theorem shortfall {α : Type} (p : Lottery α) (f : α → ℕ) (q : ℝ)
    (hq : p.Sure (fun z => Rounded (f z) q))
    (he : p.E (fun z => (f z : ℝ)) = q) (b : ℤ) :
    p.E (fun z => if (f z : ℤ) < b then (1 : ℝ) else 0) ≤ max ((b : ℝ) - q) 0 := by
  by_cases h : (b : ℝ) ≤ q
  · have e : p.E (fun z => if (f z : ℤ) < b then (1 : ℝ) else 0) = p.E (fun _ => 0) := by
      apply Lottery.same
      intro t ht
      have k := (hq t ht).close.2
      apply if_neg
      intro hf
      have hk : (f (p.outcome t) : ℤ) + 1 ≤ b := by omega
      have hk' : (f (p.outcome t) : ℝ) + 1 ≤ b := by exact_mod_cast hk
      linarith
    rw [e, Lottery.const]
    exact le_max_right _ _
  · have l : p.E (fun z => if (f z : ℤ) < b then (1 : ℝ) else 0) ≤
        p.E (fun z => (b : ℝ) - (f z : ℝ)) := by
      apply Lottery.mono
      intro t ht
      have k := (hq t ht).close.1
      have ku : (f (p.outcome t) : ℝ) < (b : ℝ) + 1 := by linarith
      have ku' : (f (p.outcome t) : ℤ) < b + 1 := by exact_mod_cast ku
      split
      · have hk : (f (p.outcome t) : ℤ) + 1 ≤ b := by omega
        have hk' : (f (p.outcome t) : ℝ) + 1 ≤ b := by exact_mod_cast hk
        linarith
      · have hk : (f (p.outcome t) : ℤ) ≤ b := by omega
        exact sub_nonneg.mpr (by exact_mod_cast hk)
    rw [Lottery.sub,Lottery.const,he] at l
    exact l.trans (le_max_left _ _)
end F07
