module
public import TamperedElephant.Below

/-! # Lower tails and a single exogenous schedule choice -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

lemma lower_tail (t : ℕ) (ht : 2 ≤ t) :
    (law half high).real {w | S nested (time t) w < ((t : ℝ) ^ 3 - 1) / 8} ≤
      512 / (t : ℝ) ^ 2 := by
  rw [← radius (by omega : 1 ≤ t)]
  apply deviation nested_sub _ (by positivity)
  intro w hw
  change S nested (time t) w < _ at hw
  rw [sq_le_sq, abs_of_pos (by positivity : 0 < (t : ℝ) ^ 3 / 16)]
  refine le_trans ?_ (neg_le_abs _)
  linarith [strong_drift ht, pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 3]

lemma choose_branch (a : ℝ) (t : ℕ) (ht : 2 ≤ t) :
    ∃ b, (t : ℝ) ^ 3 / 8 ≤ |mean (branch b) (time t) - a| := by
  by_cases h : (t : ℝ) ^ 3 / 8 ≤ a
  · exact ⟨false, by rw [zero_mean]; exact le_trans (by linarith) (neg_le_abs _)⟩
  refine ⟨true, ?_⟩
  change _ ≤ |mean nested (time t) - a|
  exact le_trans (by linarith [strong_drift ht]) (le_abs_self _)

lemma branch_bound (a : ℝ) (t : ℕ) (ht : 2 ≤ t) :
    (1 - 512 / (t : ℝ) ^ 2) / 2 ≤ joint.real
      {z | (t : ℝ) ^ 3 / 16 ≤ |switched (time t) z - a|} := by
  obtain ⟨b, hb⟩ := choose_branch a t ht
  let E := {w | |S (branch b) (time t) w - a| < (t : ℝ) ^ 3 / 16}
  have hE : MeasurableSet E :=
    measurableSet_lt ((past_S (branch b) (le_refl (time t))).meas.sub_const a).norm
      measurable_const
  have he : (law half high).real E ≤ 512 / (t : ℝ) ^ 2 := by
    rw [← radius (by omega : 1 ≤ t)]
    apply deviation (branch_sub b) _ (by positivity)
    intro w hw
    have c := abs_sub_le (mean (branch b) (time t)) (S (branch b) (time t) w) a
    rw [abs_sub_comm (mean _ _) (S _ _ _)] at c
    change |S (branch b) (time t) w - a| < _ at hw
    exact sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < (t : ℝ) ^ 3 / 16)]; linarith)
  have hcoin : (bernoulliMeasure true false half).real {b} = (1 : ℝ) / 2 := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton b)]
    cases b <;> norm_num [half]
  apply le_trans (b := joint.real ({b} ×ˢ Eᶜ))
  · unfold joint
    rw [measureReal_prod_prod, hcoin, probReal_compl_eq_one_sub hE]
    linarith
  refine measureReal_mono ?_
  rintro ⟨c, w⟩ ⟨hc, hw⟩
  change c = b at hc
  subst c
  change (t : ℝ) ^ 3 / 16 ≤ |S (branch b) (time t) w - a|
  exact le_of_not_gt (fun h ↦ hw h)

end TamperedElephant
