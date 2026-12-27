import F07.Bridge

/- The note only needs the fixed-house axiom for three-member coalitions.
   All definitions of the original rule, quota and house conditions are unchanged. -/
namespace F07
open Finset
variable {n : ℕ}

def TripleTM (M : Rule n) : Prop :=
  ∀ v w, Valid v → Valid w → ∀ h, 0 < h → ∀ T : Finset (Fin n), T.card = 3 →
    Reinforces v w h T → ∀ k, tail (M v h) T k ≤ tail (M w h) T k

def LocalBase (M : Rule n) : Prop := Total M ∧ Q M ∧ EP M ∧ TripleTM M

theorem restrict_triple {m n : ℕ} (e : m ≤ n) {M : Rule n} (hb : LocalBase M) :
    LocalBase (restrictRule e M) := by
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
  · intro v w hv hw h hh T hcard hr k
    rw [tail_map,tail_map]
    exact htm _ _ (valid_pad e hv) (valid_pad e hw) h hh _ (by rw [card_map]; exact hcard) (lift_reinforce e hr) k

namespace Six
variable {M : Rule 6}

theorem tri_input (b : LocalBase M) {w : V} (hw : Valid w) {h : ℕ} (hh : 0 < h) :
    AtInput M w h :=
  ⟨b.1 w hw h hh, b.2.1 w hw h hh, b.2.2.1 w hw h hh⟩

theorem tri_arm (b : LocalBase M) (g : G M) {w : V} {U T : Set6} {k t : ℕ}
    (hc : T.card = 3) (hw : Valid w) (hp : Tested U) (ht : 400 < t)
    (hr : Reinforces v w 400 T) : Arm M w U T k t :=
  ⟨tri_input b hw (by decide), tri_input b hw (by omega),
    b.2.2.2 v w valid hw 400 (by decide) T hc hr k,
    g w hw 400 t (by decide) ht U hp 2⟩

theorem extract_triples (hb : LocalBase M) (hg : G M) : Fourteen M := by
  refine ⟨tri_input hb valid (by decide), tri_input hb valid (by decide),
    hg v valid 400 401 (by decide) (by decide) S compTest 22, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine tri_arm hb hg (by decide) ?_ pair01.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine tri_arm hb hg (by decide) ?_ pair02.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine tri_arm hb hg (by decide) ?_ pair12.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine tri_arm hb hg (by decide) ?_ pair01.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine tri_arm hb hg (by decide) ?_ pair02.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide
  · refine tri_arm hb hg (by decide) ?_ pair12.1 (by decide) ?_
    · unfold Valid; constructor
      · intro i; fin_cases i <;> norm_num [prof]
      · norm_num [psum]
    · unfold Reinforces; constructor <;> intro i <;>
        simp only [quota,v,psum] <;> fin_cases i <;> norm_num [prof] <;> decide

end Six

theorem triples_G (n : ℕ) (hn : 6 ≤ n) :
    ¬ ∃ M : Rule n, Total M ∧ Q M ∧ EP M ∧ TripleTM M ∧ G M := by
  rintro ⟨M,t,q,e,u,g⟩
  exact Six.finite_impossible
    (Six.extract_triples (restrict_triple hn ⟨t,q,e,u⟩) (restrict_g hn q g))

theorem triples_HM (n : ℕ) (hn : 6 ≤ n) :
    ¬ ∃ M : Rule n, Total M ∧ Q M ∧ EP M ∧ TripleTM M ∧ HM M := by
  rintro ⟨M,t,q,e,u,h⟩
  exact triples_G n hn ⟨M,t,q,e,u,hm_g h⟩
end F07
