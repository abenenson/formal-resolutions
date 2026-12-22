module
public import TamperedElephant.Past

/-! # Global sign reversal on the original driving space -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

/-- Flip only the initial sign and innovations, preserving every index and copy coin. -/
def flip (w : Ω) : Ω := fun n ↦ Prod.map id Bool.not (w n)

private lemma fair_flip :
    (bernoulliMeasure true false half).map Bool.not = bernoulliMeasure true false half := by
  rw [map_bernoulliMeasure, bernoulliMeasure_def, bernoulliMeasure_def]
  have h : unitInterval.symm half = half := by ext; norm_num [half]
  rw [h, add_comm]
  rfl

private lemma flip_row (p : unitInterval) (n : ℕ) :
    (row p half n).map (Prod.map id Bool.not) = row p half n := by
  unfold row
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_of_countable Bool.not)]
  simp only [ite_self, fair_flip, Measure.map_id]

lemma flip_preserving (p : unitInterval) :
    MeasurePreserving flip (law p half) (law p half) where
  measurable := Measurable.of_eval fun i ↦
    (measurable_of_countable (Prod.map id Bool.not)).comp (measurable_pi_apply i)
  map_eq := by
    unfold flip law
    rw [Measure.infinitePi_map_pi (f := fun _ ↦ Prod.map id Bool.not)
      _ (fun _ ↦ measurable_of_countable _)]
    simp_rw [flip_row]

lemma flip_X (D : Mask) (w : Ω) (i : ℕ) : X D (flip w) i = -X D w i := by
  have e : ∀ b, sign (!b) = -sign b := by intro b; cases b <;> norm_num [sign]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [X, flip, e]
    | succ i =>
      rw [X.eq_2, X.eq_2]
      have a := ih (w (i + 1)).1.1.val (w (i + 1)).1.1.isLt
      simp only [flip, Prod.map_fst, Prod.map_snd, id_eq, e] at *
      rw [a, mul_neg]
      split <;> rfl

lemma flip_S (D : Mask) (w : Ω) (n : ℕ) : S D n (flip w) = -S D n w := by
  simp [S, flip_X, sum_neg_distrib]

lemma symmetric_mean (D : Mask) (p : unitInterval) (n : ℕ) :
    (∫ w, S D n w ∂law p half) = 0 := by
  have e := integral_map (flip_preserving p).measurable.aemeasurable
    (past_S D (le_refl n)).meas.aestronglyMeasurable (μ := law p half)
  rw [(flip_preserving p).map_eq] at e
  simp_rw [flip_S, integral_neg] at e
  linarith

end TamperedElephant
