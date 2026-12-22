module
public import StiefelAugmentation.Results

/-! # The same shortcut persists on an interval ending at one -/

@[expose] public section
open Real Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section
namespace StiefelAugmentation

variable {n p : ℕ} {U V : Frame n p}

/-- Bessel's inequality bounds the projected part of the squared speed. -/
theorem speed_bounds {β : ℝ} (hβ : 0 < β) (h1 : β ≤ 1) (c : Curve U V) (t : ℝ) :
    √β * speed 1 c t ≤ speed β c t ∧ speed β c t ≤ speed 1 c t := by
  have bound : (∑ j, ∑ i, ⟪(c.path t).val i, velocity c j t⟫ ^ 2) ≤
      ∑ j, ‖velocity c j t‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      (c.path t).property.sum_inner_products_le (s := Finset.univ) (velocity c j t)
  have scale := sub_nonneg.mpr h1
  rw [speed_one, ← Real.sqrt_mul hβ.le]
  unfold speed
  constructor
  · exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left bound scale])
  · exact Real.sqrt_le_sqrt (sub_le_self _ (mul_nonneg scale (by positivity)))

/-- Integrate the speed bounds along the same admissible curve. -/
theorem length_bounds {β : ℝ} (hβ : 0 < β) (h1 : β ≤ 1) (c : Curve U V) :
    √β * length 1 c ≤ length β c ∧ length β c ≤ length 1 c := by
  have cont : ContinuousOn (speed β c) (Icc 0 1) := by
    unfold speed
    refine ContinuousOn.sqrt (ContinuousOn.sub ?_ (ContinuousOn.const_mul ?_ _))
    · exact continuousOn_finsetSum _ fun j _ ↦ (velocity_continuous c j).norm.pow 2
    · refine continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun i _ ↦ ?_
      exact ((c.smooth i).continuousOn.inner (𝕜 := ℝ) (velocity_continuous c j)).pow 2
  have ib := cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have one := speed_continuous c
  unfold length
  rw [← intervalIntegral.integral_const_mul]
  constructor
  · exact intervalIntegral.integral_mono_on zero_le_one
      ((one.const_mul _).intervalIntegrable_of_Icc zero_le_one) ib
      fun t _ ↦ (speed_bounds hβ h1 c t).1
  · exact intervalIntegral.integral_mono_on zero_le_one ib
      (one.intervalIntegrable_of_Icc zero_le_one) fun t _ ↦ (speed_bounds hβ h1 c t).2

/-- Both infima range over the same nonempty family of curves. -/
theorem betaDist_bounds {β : ℝ} (hβ : 0 < β) (h1 : β ≤ 1) (hc : Nonempty (Curve U V)) :
    √β * betaDist 1 U V ≤ betaDist β U V ∧ betaDist β U V ≤ betaDist 1 U V := by
  obtain ⟨c⟩ := hc
  constructor
  · refine le_csInf ⟨_, mem_range_self c⟩ ?_
    rintro _ ⟨d, rfl⟩
    exact (mul_le_mul_of_nonneg_left (betaDist_le 1 d) (sqrt_nonneg β)).trans
      (length_bounds hβ h1 d).1
  · refine le_csInf ⟨_, mem_range_self c⟩ ?_
    rintro _ ⟨d, rfl⟩
    exact (betaDist_le β d).trans (length_bounds hβ h1 d).2

/-- One pair of frames works throughout the interval determined by its two distances at β = 1. -/
theorem shortcut_interval (n p : ℕ) (h : p < n) (k : n < 2 * p) :
    ∃ U V : Frame n p, Joined U V ∧ Nonempty (Curve U V) ∧
      Nonempty (Curve (pad 1 U) (pad 1 V)) ∧
      let a := betaDist 1 (pad 1 U) (pad 1 V)
      let b := betaDist 1 U V
      0 < a ∧ a < b ∧ 0 < (a / b) ^ 2 ∧ (a / b) ^ 2 < 1 ∧
      ∀ β ∈ Ioc ((a / b) ^ 2) 1, 0 < β ∧
        0 < betaDist β (pad 1 U) (pad 1 V) ∧
        betaDist β (pad 1 U) (pad 1 V) < betaDist β U V := by
  obtain ⟨U, V, ⟨c⟩, d, pos, eq, gap⟩ := curve_witness n p h k
  let a := betaDist 1 (pad 1 U) (pad 1 V)
  let b := betaDist 1 U V
  have ha : 0 < a := pos.trans_eq eq
  have hab : a < b := eq.symm.trans_lt gap
  have hb : 0 < b := ha.trans hab
  have ratio := div_pos ha hb
  have low : 0 < (a / b) ^ 2 := pow_pos ratio _
  have high : (a / b) ^ 2 < 1 := (sq_lt_one_iff₀ ratio.le).mpr ((div_lt_one hb).mpr hab)
  refine ⟨U, V, c.joined, ⟨c⟩, ⟨d⟩, ha, hab, low, high, ?_⟩
  intro β hβ
  have hp := low.trans hβ.1
  have padBounds := betaDist_bounds hp hβ.2 ⟨d⟩
  have origBounds := betaDist_bounds hp hβ.2 ⟨c⟩
  have strict : a < √β * b := (div_lt_iff₀ hb).mp (Real.lt_sqrt_of_sq_lt hβ.1)
  exact ⟨hp, (mul_pos (Real.sqrt_pos.mpr hp) ha).trans_le padBounds.1,
    padBounds.2.trans_lt (strict.trans_le origBounds.1)⟩

end StiefelAugmentation
