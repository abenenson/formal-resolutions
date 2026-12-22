module
public import StiefelAugmentation.Basic

/-! # Product of spheres lower bound and three equal length legs -/

@[expose] public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

variable {n p : ℕ} {U V : Frame n p}

/-- Product distance of two tuples of unit vectors. -/
def productDist (X Y : Frame n p) :=
  √(∑ j, angle (X.val j) (Y.val j) ^ 2)

lemma speed_continuous (c : Curve U V) : ContinuousOn (speed 1 c) (Icc 0 1) := by
  simp only [funext (speed_one c)]
  exact (continuousOn_finsetSum _ fun j _ ↦
    (velocity_continuous c j).norm.pow 2).sqrt

/-- The columnwise lower bounds combine by Cauchy–Schwarz, before taking the infimum. -/
theorem productDist_le (c : Curve U V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    productDist (c.path a) (c.path b) ≤ ∫ t in a..b, speed 1 c t := by
  let w := fun j ↦ angle ((c.path a).val j) ((c.path b).val j)
  let d := productDist (c.path a) (c.path b)
  have d0 : 0 ≤ d := sqrt_nonneg _
  have ds : d ^ 2 = ∑ j, w j ^ 2 := Real.sq_sqrt (by positivity)
  rcases d0.eq_or_lt with e | pos
  · rw [show productDist (c.path a) (c.path b) = 0 from e.symm]
    exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sqrt_nonneg _
  have sub := Icc_subset_Icc ha hb
  have bounds (j : Fin p) : w j ≤ ∫ t in a..b, ‖velocity c j t‖ := by
    refine angle_le_length (f := fun t ↦ (c.path t).val j) (v := velocity c j)
      hab ((c.smooth j).continuousOn.mono sub)
      (fun x _ ↦ (c.path x).property.1 j) ((velocity_continuous c j).mono sub) ?_
    intro x hx
    have h := (c.smooth j).differentiableOn one_ne_zero x (sub (mem_Icc_of_Ico hx))
    exact h.hasDerivWithinAt.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGT_of_mem hx) sub)
  let f := fun j t ↦ w j * ‖velocity c j t‖
  have fc (j) : ContinuousOn (f j) (Icc a b) :=
    ((velocity_continuous c j).mono sub).norm.const_mul _
  apply le_of_mul_le_mul_left _ pos
  calc
    d * d = ∑ j, w j ^ 2 := by rw [← sq, ds]
    _ ≤ ∑ j, ∫ t in a..b, f j t := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [f]
      rw [intervalIntegral.integral_const_mul, sq]
      exact mul_le_mul_of_nonneg_left (bounds j) (angle_nonneg _ _)
    _ = ∫ t in a..b, ∑ j, f j t :=
      (intervalIntegral.integral_finsetSum fun j _ ↦
        (fc j).intervalIntegrable_of_Icc hab).symm
    _ ≤ ∫ t in a..b, d * speed 1 c t := by
      refine intervalIntegral.integral_mono_on hab
        ((continuousOn_finsetSum _ fun j _ ↦ fc j).intervalIntegrable_of_Icc hab)
        (((speed_continuous c).mono sub).const_mul d |>.intervalIntegrable_of_Icc hab) ?_
      intro t _
      rw [speed_one]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, ds, Real.sq_sqrt (by positivity)]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ w (fun j ↦ ‖velocity c j t‖)
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Split by accumulated length. No strict monotonicity of the parameter is needed. -/
theorem thirds (c : Curve U V) :
    ∃ X Y : Frame n p, productDist U X ≤ length 1 c / 3 ∧
      productDist X Y ≤ length 1 c / 3 ∧ productDist Y V ≤ length 1 c / 3 := by
  let F := fun x ↦ ∫ t in (0 : ℝ)..x, speed 1 c t
  have integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :=
    ((speed_continuous c).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc
      (μ := volume) hab
  have cf : ContinuousOn F (Icc 0 1) := by
    have h := (speed_continuous c).integrableOn_Icc (μ := volume)
    rw [← uIcc_of_le (zero_le_one' ℝ)] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval h
  have f0 : F 0 = 0 := by simp [F]
  have f1 : F 1 = length 1 c := rfl
  have nn : 0 ≤ length 1 c :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sqrt_nonneg _
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc zero_le_one cf
    (show length 1 c / 3 ∈ Icc (F 0) (F 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hx.2
    (cf.mono (Icc_subset_Icc_left hx.1))
    (show 2 * length 1 c / 3 ∈ Icc (F x) (F 1) from ⟨by linarith, by linarith⟩)
  have leg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      productDist (c.path a) (c.path b) ≤ F b - F a := by
    have h : F a + (∫ t in a..b, speed 1 c t) = F b :=
      intervalIntegral.integral_add_adjacent_intervals
        (integrable le_rfl ha (hab.trans hb)) (integrable ha hab hb)
    linarith [productDist_le c ha hab hb]
  have h₁ := leg le_rfl hx.1 hx.2
  have h₃ := leg (hx.1.trans hy.1) hy.2 le_rfl
  rw [c.start] at h₁
  rw [c.finish] at h₃
  exact ⟨c.path x, c.path y, by linarith, by linarith [leg hx.1 hy.1 hy.2], by linarith⟩
