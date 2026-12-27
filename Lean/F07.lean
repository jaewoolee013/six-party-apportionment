import F07.Triples
import F07.Bridge
import F07.Witness
import F07.Reduction

namespace F07
theorem impossibleG (n : ℕ) (hn : 6 ≤ n) (M : Rule n)
    (ht : Total M) (hq : Q M) (he : EP M) (hm : TM M) (hg : G M) : False :=
  Six.six_impossible (restrict_base hn ⟨ht,hq,he,hm⟩) (restrict_g hn hq hg)

theorem impossibleHM (n : ℕ) (hn : 6 ≤ n) (M : Rule n)
    (ht : Total M) (hq : Q M) (he : EP M) (hm : TM M) (hh : HM M) : False :=
  impossibleG n hn M ht hq he hm (hm_g hh)

theorem fC07 : TargetG := by
  rintro n hn ⟨M,⟨ht,hq,he,hm⟩,hg⟩
  exact impossibleG n hn M ht hq he hm hg

theorem fC07_house : TargetHM := by
  rintro n hn ⟨M,⟨ht,hq,he,hm⟩,hh⟩
  exact impossibleHM n hn M ht hq he hm hh
end F07

namespace Apportion
open F07
theorem no_table_G : QuestionG := by
  rintro n hn ⟨p,c,g⟩
  exact fC07 n hn ⟨asRule c,base c,group c g⟩

theorem no_table_HM : QuestionHM := by
  rintro n hn ⟨p,c,h⟩
  exact fC07_house n hn ⟨asRule c,base c,house c h⟩
end Apportion

namespace F07
variable {n : ℕ}

/-- Common monotone paths on every finite horizon. No finite support
    requirement across infinitely many houses or different vote profiles. -/
def Paths (M : Rule n) : Prop :=
  ∀ v, Valid v → ∀ H : ℕ, 0 < H →
    ∃ c : Lottery (ℕ → Seats n),
      (∀ h, 0 < h → h ≤ H → ∀ f, c.E (fun z => f (z h)) = (M v h).E f) ∧
      c.Sure (fun z => ∀ h, 0 < h → h < H → ∀ i, z h i ≤ z (h+1) i)

theorem paths_hm {M : Rule n} (h : Paths M) : HM M := by
  intro v hv t ht
  obtain ⟨c,e,s⟩ := h v hv (t+1) (Nat.succ_pos _)
  exact ⟨c.map (fun z => (z t,z (t+1))), e t ht (Nat.le_succ _),
    e (t+1) (Nat.succ_pos _) le_rfl, fun a ha => s a ha t ht (Nat.lt_succ_self _)⟩

theorem no_paths (n : ℕ) (hn : 6 ≤ n) :
    ¬ ∃ M : Rule n, Base M ∧ Paths M := by
  rintro ⟨M,b,h⟩
  exact fC07_house n hn ⟨M,b,paths_hm h⟩
end F07
