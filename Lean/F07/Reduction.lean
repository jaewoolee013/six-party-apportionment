import F07.Base
noncomputable section
namespace F07
open Finset

variable {m n : ℕ} (e : m ≤ n)

noncomputable def pad (_e : m ≤ n) (v : Votes m) : Votes n :=
  fun j => if h : j.val < m then v ⟨j.val,h⟩ else 0

theorem pad_at (v : Votes m) (i : Fin m) : pad e v (Fin.castLEEmb e i) = v i := by
  change (if h : i.val < m then v ⟨i.val,h⟩ else 0) = v i
  rw [dif_pos i.isLt]

theorem pad_sum (v : Votes m) : ∑ j, pad e v j = ∑ i, v i := by
  let S := univ.map (Fin.castLEEmb e)
  have h : ∑ j ∈ S, pad e v j = ∑ j, pad e v j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    have ht : ¬ j.val < m := fun l => hj (mem_map.mpr ⟨⟨j.val,l⟩, mem_univ _, rfl⟩)
    exact dif_neg ht
  rw [← h]
  simp only [S, sum_map, pad_at]

theorem valid_pad {v : Votes m} (hv : Valid v) : Valid (pad e v) := by
  constructor
  · intro j
    unfold pad
    split
    · exact hv.1 _
    · exact le_rfl
  · rw [pad_sum]; exact hv.2

theorem quota_pad (v : Votes m) (h : ℕ) (i : Fin m) :
    quota (pad e v) h (Fin.castLEEmb e i) = quota v h i := by
  unfold quota
  rw [pad_sum, pad_at]

theorem quota_extra {j : Fin n} (hj : ¬ j.val < m) (v : Votes m) (h : ℕ) :
    quota (pad e v) h j = 0 := by simp [quota, pad, hj]

noncomputable def restrictRule (M : Rule n) : Rule m :=
  fun v h => (M (pad e v) h).map (fun x i => x (Fin.castLEEmb e i))

theorem restrict_sum {M : Rule n} (hq : Q M) {v : Votes m} (hv : Valid v)
    {h : ℕ} (hh : 0 < h) :
    (M (pad e v) h).Sure (fun x => ∑ i, x (Fin.castLEEmb e i) = ∑ j, x j) := by
  intro t ht
  rw [← sum_map]
  apply sum_subset (subset_univ _)
  intro j _ hj
  have h0 : ¬ j.val < m := fun l => hj (mem_map.mpr ⟨⟨j.val,l⟩, mem_univ _, rfl⟩)
  have u := hq _ (valid_pad e hv) h hh t ht j
  rw [quota_extra e h0] at u
  exact Nat.eq_zero_of_le_zero (u.upper (by simp))

theorem tail_map (M : Rule n) (v : Votes m) (h : ℕ) (T : Finset (Fin m)) (k : ℕ) :
    tail (restrictRule e M v h) T k =
      tail (M (pad e v) h) (T.map (Fin.castLEEmb e)) k := by
  simp only [tail, Lottery.E, restrictRule, Lottery.map, event, sum_map]

theorem tail_comp {M : Rule n} (hq : Q M) {v : Votes m} (hv : Valid v)
    {h : ℕ} (hh : 0 < h) (T : Finset (Fin m)) (k : ℕ) :
    tail (restrictRule e M v h) Tᶜ k =
      tail (M (pad e v) h) (T.map (Fin.castLEEmb e))ᶜ k := by
  rw [tail_map]
  apply Lottery.same
  intro t ht
  let x := (M (pad e v) h).outcome t
  have ht' : ∑ i, x (Fin.castLEEmb e i) = ∑ j, x j := restrict_sum e hq hv hh t ht
  have he : ∑ j ∈ Tᶜ.map (Fin.castLEEmb e), x j =
      ∑ j ∈ (T.map (Fin.castLEEmb e))ᶜ, x j := by
    have s := sum_compl_add_sum T (fun i => x (Fin.castLEEmb e i))
    have u := sum_compl_add_sum (T.map (Fin.castLEEmb e)) x
    rw [sum_map] at u
    rw [sum_map]
    exact Nat.add_right_cancel ((s.trans ht').trans u.symm)
  change event _ _ x = event _ _ x
  unfold event
  rw [he]

theorem lift_reinforce {v w : Votes m} {h : ℕ} {T : Finset (Fin m)}
    (hr : Reinforces v w h T) :
    Reinforces (pad e v) (pad e w) h (T.map (Fin.castLEEmb e)) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    rw [quota_pad,quota_pad]
    exact hr.1 i hi
  · intro j hj
    by_cases h0 : j.val < m
    · let i : Fin m := ⟨j.val,h0⟩
      have hi : i ∉ T := fun hi => hj (mem_map.mpr ⟨i,hi,rfl⟩)
      change quota _ _ (Fin.castLEEmb e i) ≤ quota _ _ (Fin.castLEEmb e i)
      rw [quota_pad,quota_pad]
      exact hr.2 _ hi
    · rw [quota_extra e h0,quota_extra e h0]

theorem restrict_base {M : Rule n} (hb : Base M) : Base (restrictRule e M) := by
  obtain ⟨hs,hq,hep,htm⟩ := hb
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv h hh t ht
    exact (restrict_sum e hq hv hh t ht).trans (hs _ (valid_pad e hv) h hh t ht)
  · intro v hv h hh t ht i
    rw [← quota_pad e v h i]
    exact hq _ (valid_pad e hv) h hh t ht _
  · intro v hv h hh i
    rw [← quota_pad e v h i]
    exact hep _ (valid_pad e hv) h hh _
  · intro v w hv hw h hh T hr k
    rw [tail_map,tail_map]
    exact htm _ _ (valid_pad e hv) (valid_pad e hw) h hh _ (lift_reinforce e hr) k

theorem restrict_g {M : Rule n} (hq : Q M) (hg : G M) : G (restrictRule e M) := by
  intro v hv h u hh hu T hT k
  obtain ⟨i,j,hij,ht⟩ := hT
  let p := Fin.castLEEmb e
  have hne := p.injective.ne hij
  have pair : ({i,j} : Finset (Fin m)).map p = {p i,p j} := by simp
  rcases ht with rfl|rfl
  · rw [tail_map,tail_map]
    exact hg _ (valid_pad e hv) h u hh hu _ ⟨_,_,hne,Or.inl pair⟩ k
  · rw [tail_comp e hq hv hh,tail_comp e hq hv (hh.trans hu)]
    exact hg _ (valid_pad e hv) h u hh hu _ ⟨_,_,hne,Or.inr (congrArg (fun s => sᶜ) pair)⟩ k
end F07
