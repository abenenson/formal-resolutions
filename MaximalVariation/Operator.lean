module
public import MaximalVariation.Smooth

/-! # Real averages and a uniform bound for kernel perturbations -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff
namespace PaperLib.MeasureTheory

variable {φ ψ : ℝ → ℝ} {h x r L q ε : ℝ}

/-- Only these properties enter the comparison of maximal operators. -/
structure UnitKernel (φ : ℝ → ℝ) : Prop where
  nn : ∀ y, 0 ≤ φ y
  int : Integrable φ
  mass : ∫ y, φ y = 1

lemma densityNearBox.unit (hd : densityNearBox φ ε) : UnitKernel φ :=
  ⟨hd.1, hd.2.2.2.1, hd.2.2.2.2.1⟩

lemma collar_nn (h x : ℝ) : 0 ≤ collar h x := by
  unfold collar
  split_ifs <;> norm_num

lemma collar_le (h x : ℝ) : collar h x ≤ 2 := by
  unfold collar
  split_ifs <;> norm_num

lemma collar_meas (h : ℝ) : Measurable (collar h) := by
  unfold collar
  apply Measurable.ite (measurableSet_le (continuous_abs.measurable) measurable_const)
    measurable_const
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable) measurable_const)
    measurable_const measurable_const

/-- Density seen from the center x at radius r. -/
def weight (φ : ℝ → ℝ) (x r y : ℝ) := r⁻¹ * φ (r⁻¹ * (x - y))

lemma weight_int (hi : Integrable φ) (x : ℝ) (hr : 0 < r) : Integrable (weight φ x r) :=
  ((hi.comp_mul_left' (inv_ne_zero hr.ne')).comp_sub_left x).const_mul _

lemma weight_mass (φ : ℝ → ℝ) (x : ℝ) (hr : 0 < r) :
    ∫ y, weight φ x r y = ∫ y, φ y := by
  unfold weight
  rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ φ (r⁻¹ * y)),
    Measure.integral_comp_inv_mul_left, abs_of_pos hr, smul_eq_mul, inv_mul_cancel_left₀ hr.ne']

/-- The value before taking the supremum. -/
def response (φ : ℝ → ℝ) (h x r : ℝ) := ∫ y, weight φ x r y * collar h y

lemma response_int (hi : Integrable φ) (h x : ℝ) (hr : 0 < r) :
    Integrable fun y ↦ weight φ x r y * collar h y :=
  (weight_int hi x hr).mul_bdd (c := 2) (collar_meas _).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (collar_nn _ _)]; exact collar_le _ _)

lemma UnitKernel.wn (k : UnitKernel φ) (x : ℝ) (hr : 0 < r) (y : ℝ) :
    0 ≤ weight φ x r y := mul_nonneg (inv_nonneg.mpr hr.le) (k.nn _)

lemma UnitKernel.bounds (k : UnitKernel φ) (h x : ℝ) (hr : 0 < r) :
    0 ≤ response φ h x r ∧ response φ h x r ≤ 2 := by
  refine ⟨integral_nonneg fun y ↦ mul_nonneg (k.wn x hr y) (collar_nn _ _), ?_⟩
  calc
    _ ≤ ∫ y, weight φ x r y * 2 := integral_mono (response_int k.int h x hr)
      ((weight_int k.int x hr).mul_const 2)
      fun y ↦ mul_le_mul_of_nonneg_left (collar_le _ _) (k.wn x hr y)
    _ = 2 := by rw [integral_mul_const, weight_mass _ x hr, k.mass, one_mul]

lemma UnitKernel.sup_eq (k : UnitKernel φ) (h x : ℝ) :
    eConvMaximal volume φ (collar h) x =
      ⨆ t : {t : ℝ // 0 < t}, ENNReal.ofReal (response φ h x t.val) := by
  unfold eConvMaximal
  apply iSup_congr
  intro t
  unfold response
  rw [ofReal_integral_eq_lintegral_ofReal (response_int k.int h x t.property)
    (Eventually.of_forall fun y ↦ mul_nonneg (k.wn x t.property y) (collar_nn _ _))]
  apply lintegral_congr
  intro y
  rw [Real.eNorm_eq_ofReal (collar_nn h y), ENNReal.ofReal_mul (k.wn x t.property y), mul_comm]
  simp [weight, convDilate, finrank_self]

/-- All extended suprema used in the real comparison are finite. -/
theorem UnitKernel.finite (k : UnitKernel φ) (h x : ℝ) :
    eConvMaximal volume φ (collar h) x ≠ ⊤ := by
  rw [k.sup_eq]
  exact ((iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (k.bounds h x t.property).2).trans_lt
    ENNReal.ofReal_lt_top).ne

lemma UnitKernel.lower (k : UnitKernel φ) (h x : ℝ) (hr : 0 < r) :
    response φ h x r ≤ convMaximal volume φ (collar h) x := by
  have a : ENNReal.ofReal (response φ h x r) ≤ eConvMaximal volume φ (collar h) x := by
    rw [k.sup_eq]
    exact le_iSup (fun t : {t : ℝ // 0 < t} ↦ ENNReal.ofReal (response φ h x t.val)) ⟨r, hr⟩
  simpa [convMaximal, ENNReal.toReal_ofReal (k.bounds h x hr).1] using
    ENNReal.toReal_mono (k.finite h x) a

lemma UnitKernel.upper (k : UnitKernel φ) {b : ℝ}
    (hb : ∀ r, 0 < r → response φ h x r ≤ b) :
    convMaximal volume φ (collar h) x ≤ b := by
  have h0 := (k.bounds h x one_pos).1.trans (hb 1 one_pos)
  have a : eConvMaximal volume φ (collar h) x ≤ ENNReal.ofReal b := by
    rw [k.sup_eq]
    exact iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (hb _ t.property)
  simpa [convMaximal, ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top a

lemma response_change (k : UnitKernel φ) (j : UnitKernel ψ) (h x : ℝ) (hr : 0 < r) :
    |response φ h x r - response ψ h x r| ≤ 2 * ∫ y, |φ y - ψ y| := by
  let D := fun y ↦ |φ y - ψ y|
  have hd : Integrable D := (k.int.sub j.int).abs
  unfold response
  rw [← integral_sub (response_int k.int h x hr) (response_int j.int h x hr)]
  calc
    _ ≤ ∫ y, |weight φ x r y * collar h y - weight ψ x r y * collar h y| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ y, 2 * weight D x r y := by
      apply integral_mono ((response_int k.int h x hr).sub (response_int j.int h x hr)).abs
        ((weight_int hd x hr).const_mul _)
      intro y
      simp only [Pi.sub_apply, weight, D, ← sub_mul, ← mul_sub, abs_mul,
        abs_of_nonneg (collar_nn _ _), abs_of_pos (inv_pos.mpr hr)]
      rw [mul_comm _ (collar h y)]
      exact mul_le_mul_of_nonneg_right (collar_le _ _) (by positivity)
    _ = _ := by rw [integral_const_mul, weight_mass D x hr]

/-- The same L1 error controls all centers, even at jumps of the input. -/
theorem maximal_change (k : UnitKernel φ) (j : UnitKernel ψ) (h x : ℝ) :
    |convMaximal volume φ (collar h) x - convMaximal volume ψ (collar h) x| ≤
      2 * ∫ y, |φ y - ψ y| := by
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply k.upper
    intro r hr
    linarith [(abs_le.mp (response_change k j h x hr)).2, j.lower h x hr]
  · apply sub_le_iff_le_add.mpr
    apply j.upper
    intro r hr
    linarith [(abs_le.mp (response_change k j h x hr)).1, k.lower h x hr]

end PaperLib.MeasureTheory
