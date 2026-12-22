module
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Angular displacement is bounded by integrated speed -/

public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma half_chord {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2 * arcsin (‖y - x‖ / 2) = angle x y := by
  have h : ‖y - x‖ / 2 = sin (angle x y / 2) := by
    rw [sin_half_eq_sqrt (angle_nonneg _ _) (by linarith [angle_le_pi x y, pi_pos])]
    symm
    apply (Real.sqrt_eq_iff_eq_sq _ (by positivity)).2
    · rw [div_pow, norm_sub_sq_real, hx, hy, real_inner_comm,
        inner_eq_cos_angle_of_norm_eq_one hx hy]
      ring
    · linarith [cos_le_one (angle x y)]
  rw [h, arcsin_sin (by linarith [angle_nonneg x y, pi_pos])
    (by linarith [angle_le_pi x y])]
  ring

private lemma rightSpeed {f : ℝ → E} {v : E} {x : ℝ}
    (h : HasDerivWithinAt f v (Ioi x) x) :
    HasDerivWithinAt (fun z ↦ 2 * arcsin (‖f z - f x‖ / 2)) ‖v‖ (Ioi x) x := by
  have d : HasDerivWithinAt (fun z ↦ ‖f z - f x‖) ‖v‖ (Ioi x) x := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)]
    rw [hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)] at h
    refine h.norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change x < z at hz
    simp [slope_def_field, slope_def_module, norm_smul, abs_of_pos (sub_pos.mpr hz),
      div_eq_inv_mul]
  have e : HasDerivAt arcsin 1 (‖f x - f x‖ / 2) := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  simpa [Function.comp_def, ← mul_div_assoc, mul_div_cancel₀] using
    (e.comp_hasDerivWithinAt x (d.div_const 2)).const_mul 2

/-- The round lower bound on a subinterval, including at antipodes. -/
theorem angle_le_length {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} {v : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hu : ∀ x ∈ Icc a b, ‖f x‖ = 1)
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt f (v x) (Ioi x) x) :
    angle (f a) (f b) ≤ ∫ t in a..b, ‖v t‖ := by
  let g := IccExtend hab (fun t ↦ ‖v t‖)
  have gc : Continuous g := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hv.norm)
  have ge (x) (hx : x ∈ Icc a b) : g x = ‖v x‖ := IccExtend_of_mem _ _ hx
  have ha := hu a (left_mem_Icc.mpr hab)
  have cont : ContinuousOn (fun t ↦ angle (f a) (f t)) (Icc a b) := by
    apply ContinuousOn.congr
      ((hf.sub continuousOn_const).norm.div_const 2 |>.arcsin |>.const_mul 2)
    intro t ht
    exact (half_chord ha (hu t ht)).symm
  let B := fun x ↦ ∫ t in a..x, g t
  have d (x) : HasDerivAt B (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      (gc.stronglyMeasurableAtFilter volume _) gc.continuousAt
  have h0 : angle (f a) (f a) ≤ B a := by
    rw [angle_self (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
    simp [B]
  have le : angle (f a) (f b) ≤ B b := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary cont h0
      (continuous_iff_continuousAt.mpr fun x ↦ (d x).continuousAt).continuousOn
      (B' := g) (fun x _ ↦ (d x).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hab)
    intro x hx r hr
    rw [ge x (mem_Icc_of_Ico hx)] at hr
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)).mp
      (rightSpeed (hd x hx))
    apply Eventually.frequently
    filter_upwards [ht.eventually (gt_mem_nhds hr), Icc_mem_nhdsGT_of_mem hx,
      self_mem_nhdsWithin] with z hz hz' hxz
    refine lt_of_le_of_lt ?_ hz
    simp only [slope_def_field, sub_self, norm_zero, zero_div, arcsin_zero, mul_zero, sub_zero]
    rw [half_chord (hu x (mem_Icc_of_Ico hx)) (hu z hz')]
    exact div_le_div_of_nonneg_right (by linarith [angle_le_angle_add_angle (f a) (f x) (f z)])
      (sub_nonneg.mpr (le_of_lt hxz))
  exact le.trans_eq (intervalIntegral.integral_congr (uIcc_of_le hab ▸ ge))

end StiefelAugmentation
