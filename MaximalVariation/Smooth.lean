module
public import MaximalVariation.Basic
public import Mathlib.Analysis.Convolution

/-! # Gaussian regularization of box mixtures -/
public section
noncomputable section
open Filter MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff
namespace PaperLib.MeasureTheory

variable {R L q h : ℝ} {v : ℝ≥0} {φ ψ : ℝ → ℝ}

lemma box_indicator (R : ℝ) :
    uniformBox R = (Icc (-R) R).indicator (fun _ ↦ (2 * R)⁻¹) := by
  ext x
  simp [uniformBox, indicator, abs_le]

lemma box_int (R : ℝ) : Integrable (uniformBox R) := by
  rw [box_indicator, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (measure_Icc_lt_top.ne)

lemma box_mass (hr : 0 < R) : (∫ x, uniformBox R x) = 1 := by
  rw [box_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  field_simp
  ring

lemma box_nn (hr : 0 < R) (x : ℝ) : 0 ≤ uniformBox R x := by
  unfold uniformBox
  split <;> positivity

lemma box_rad (hr : 0 < R) : IsRadiallyDecreasing (uniformBox R) := by
  intro x y hxy
  simp only [Real.norm_eq_abs] at hxy
  by_cases hy : |y| ≤ R
  · simp [uniformBox, hy, hxy.trans hy]
  · simpa [uniformBox, hy] using box_nn hr x

lemma smooth_int (v : ℝ≥0) (hi : Integrable φ) : Integrable (gaussianSmooth v φ) :=
  hi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (integrable_gaussianPDFReal 0 v)

lemma smooth_mass (hv : v ≠ 0) (hi : Integrable φ) (hm : ∫ x, φ x = 1) :
    ∫ x, gaussianSmooth v φ x = 1 := by
  have a := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hi (integrable_gaussianPDFReal 0 v)
  rw [hm, integral_gaussianPDFReal_eq_one 0 hv] at a
  exact a.trans (one_mul _)

lemma smooth_nn (v : ℝ≥0) (hn : ∀ x, 0 ≤ φ x) (x : ℝ) : 0 ≤ gaussianSmooth v φ x :=
  integral_nonneg fun y ↦ mul_nonneg (hn y) (gaussianPDFReal_nonneg _ _ _)

lemma gaussian_cd (v : ℝ≥0) : ContDiff ℝ ∞ (gaussianPDFReal 0 v) := by
  rw [gaussianPDFReal_def]
  simp only [div_eq_mul_inv]
  fun_prop

lemma smooth_even (v : ℝ≥0) (he : Function.Even φ) : Function.Even (gaussianSmooth v φ) := by
  intro x
  unfold gaussianSmooth
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with y
  rw [he y, show -x - -y = -(x - y) by ring]
  simp only [gaussianPDFReal, sub_zero, neg_sq]

lemma smooth_box_formula (hr : 0 < R) (v : ℝ≥0) (x : ℝ) :
    gaussianSmooth v (uniformBox R) x = (2 * R)⁻¹ *
      ∫ y in (x - R)..(x + R), gaussianPDFReal 0 v y := by
  unfold gaussianSmooth
  rw [box_indicator]
  rw [show (fun y ↦ (Icc (-R) R).indicator (fun _ ↦ (2 * R)⁻¹) y *
      gaussianPDFReal 0 v (x - y)) = (Icc (-R) R).indicator
      (fun y ↦ (2 * R)⁻¹ * gaussianPDFReal 0 v (x - y)) by
        ext y; by_cases hy : y ∈ Icc (-R) R <;> simp [hy],
    integral_indicator measurableSet_Icc, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hr.le),
    intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]

lemma smooth_box_reg (hr : 0 < R) (hv : 0 < v) :
    ContDiff ℝ ∞ (gaussianSmooth v (uniformBox R)) ∧
    StrictAntiOn (gaussianSmooth v (uniformBox R)) (Ici 0) := by
  let G := gaussianPDFReal 0 v
  let P := fun t ↦ ∫ y in (0 : ℝ)..t, G y
  have hc : Continuous G := (gaussian_cd v).continuous
  have hp (t : ℝ) : HasDerivAt P (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have form : gaussianSmooth v (uniformBox R) =
      fun x ↦ (2 * R)⁻¹ * (P (x + R) - P (x - R)) := by
    ext x
    rw [smooth_box_formula hr]
    unfold P
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hd (x : ℝ) : HasDerivAt (gaussianSmooth v (uniformBox R))
      ((2 * R)⁻¹ * (G (x + R) - G (x - R))) x := by
    rw [form]
    simpa using (((hp (x + R)).comp x ((hasDerivAt_id' x).add_const R)).sub
      ((hp (x - R)).comp x ((hasDerivAt_id' x).sub_const R))).const_mul ((2 * R)⁻¹)
  have hcd : ContDiff ℝ ∞ (gaussianSmooth v (uniformBox R)) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    rw [show deriv (gaussianSmooth v (uniformBox R)) = _ from funext fun x ↦ (hd x).deriv]
    have : ContDiff ℝ ∞ G := gaussian_cd v
    fun_prop
  refine ⟨hcd, strictAntiOn_of_deriv_neg (convex_Ici _) hcd.continuous.continuousOn ?_⟩
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hd x).deriv]
  refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ?_)
  have hv' : 0 < (v : ℝ) := hv
  simp only [G, gaussianPDFReal, sub_zero]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

lemma mix_int (L q : ℝ) : Integrable (twoBox L q) :=
  ((box_int 1).const_mul (1 - q)).add ((box_int L).const_mul q)

lemma mix_mass (hl : 0 < L) (q : ℝ) : ∫ x, twoBox L q x = 1 := by
  unfold twoBox
  rw [integral_add ((box_int 1).const_mul _) ((box_int L).const_mul _),
    integral_const_mul, integral_const_mul, box_mass hl, box_mass one_pos]
  ring

lemma mix_nn (hl : 0 < L) (hq : 0 < q) (hq' : q < 1) (x : ℝ) : 0 ≤ twoBox L q x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hq'.le) (box_nn one_pos x))
    (mul_nonneg hq.le (box_nn hl x))

lemma mix_rad (hl : 0 < L) (hq : 0 < q) (hq' : q < 1) : IsRadiallyDecreasing (twoBox L q) :=
  fun _ _ hxy ↦ add_le_add
    (mul_le_mul_of_nonneg_left (box_rad one_pos hxy) (sub_nonneg.mpr hq'.le))
    (mul_le_mul_of_nonneg_left (box_rad hl hxy) hq.le)

lemma mix_even (L q : ℝ) : Function.Even (twoBox L q) := by
  intro x
  simp [twoBox, uniformBox]

lemma box_cts {x : ℝ} (hx : |x| ≠ R) : ContinuousAt (uniformBox R) x := by
  rcases hx.lt_or_gt with h | h
  · apply (continuousAt_const (y := (2 * R)⁻¹)).congr
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds h)] with y hy
    exact (ite_eq_left (show |y| ≤ R from le_of_lt hy)).symm
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds h)] with y hy
    exact (ite_eq_right (show ¬ |y| ≤ R from not_le.mpr hy)).symm

lemma mix_cts (L q : ℝ) : ∀ᵐ x ∂volume, ContinuousAt (twoBox L q) x := by
  filter_upwards [volume.ae_ne L, volume.ae_ne (-L), volume.ae_ne (1 : ℝ),
    volume.ae_ne (-1 : ℝ)] with x h1 h2 h3 h4
  have a : |x| ≠ L := by rw [abs_eq_max_neg]; cases max_choice x (-x) <;> grind
  have b : |x| ≠ 1 := by rw [abs_eq_max_neg]; cases max_choice x (-x) <;> grind
  exact ((box_cts b).const_mul (1 - q)).add ((box_cts a).const_mul q)

lemma smooth_reg (hl : 0 < L) (hq : 0 < q) (hq' : q < 1) (hv : 0 < v) :
    ContDiff ℝ ∞ (gaussianSmooth v (twoBox L q)) ∧
    StrictAntiOn (gaussianSmooth v (twoBox L q)) (Ici 0) := by
  have form : gaussianSmooth v (twoBox L q) = fun x ↦
      (1 - q) * gaussianSmooth v (uniformBox 1) x + q * gaussianSmooth v (uniformBox L) x := by
    ext x
    have hi (R : ℝ) : Integrable fun y ↦ uniformBox R y * gaussianPDFReal 0 v (x - y) := by
      rw [box_indicator]
      convert (((integrable_gaussianPDFReal 0 v).comp_sub_left x).const_mul
        ((2 * R)⁻¹)).indicator (measurableSet_Icc (a := -R) (b := R)) using 1
      ext y
      by_cases hy : y ∈ Icc (-R) R <;> simp [hy]
    unfold gaussianSmooth twoBox
    simp_rw [add_mul, mul_assoc]
    rw [integral_add ((hi 1).const_mul _) ((hi L).const_mul _),
      integral_const_mul, integral_const_mul]
  obtain ⟨c, d⟩ := smooth_box_reg one_pos hv
  obtain ⟨e, f⟩ := smooth_box_reg hl hv
  rw [form]
  refine ⟨(contDiff_const.mul c).add (contDiff_const.mul e), ?_⟩
  intro x hx y hy hxy
  exact add_lt_add (mul_lt_mul_of_pos_left (d hx hy hxy) (sub_pos.mpr hq'))
    (mul_lt_mul_of_pos_left (f hx hy hxy) hq)

private def sqVar (c : ℝ) : ℝ≥0 := ⟨c ^ 2, sq_nonneg _⟩

private lemma sqVar_pos {c : ℝ} (hc : 0 < c) : 0 < sqVar c :=
  show (0 : ℝ) < c ^ 2 by positivity

private lemma smooth_limit (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) {x : ℝ}
    (hx : ContinuousAt φ x) :
    Tendsto (fun n : ℕ ↦ gaussianSmooth (sqVar (1 / (n + 1 : ℝ))) φ x) atTop (𝓝 (φ x)) := by
  let μ := gaussianReal 0 1
  let c := fun n : ℕ ↦ 1 / (n + 1 : ℝ)
  let F := fun n y ↦ φ (x - c n * y)
  have he (n : ℕ) : gaussianSmooth (sqVar (c n)) φ x = ∫ y, F n y ∂μ := by
    have map : μ.map (c n * ·) = gaussianReal 0 (sqVar (c n)) := by
      simp [μ, gaussianReal_map_const_mul, sqVar]
      rfl
    change _ = ∫ y, (fun z ↦ φ (x - z)) (c n * y) ∂μ
    rw [← integral_map (φ := (c n * ·)) (f := fun z ↦ φ (x - z)) (by fun_prop) (by
      exact (hm.comp (show Measurable (fun z ↦ x - z) by fun_prop)).aestronglyMeasurable),
      map, integral_gaussianReal_eq_integral_smul (sqVar_pos (by unfold c; positivity)).ne']
    unfold gaussianSmooth
    rw [← integral_sub_left_eq_self _ volume x]
    simp only [smul_eq_mul, sub_sub_cancel, mul_comm]
  have ht : Tendsto (fun n ↦ ∫ y, F n y ∂μ) atTop (𝓝 (∫ _ : ℝ, φ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hm.comp (show Measurable (fun y ↦ x - c n * y) by fun_prop)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
    · exact hb _
    filter_upwards with y
    apply hx.tendsto.comp (f := fun n ↦ x - c n * y)
    simpa using (tendsto_const_nhds (x := x)).sub
      ((show Tendsto c atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).mul_const y)
  simp only [← he, integral_const, probReal_univ, one_smul] at ht
  exact ht

/-- Integrated convergence via the reverse triangle inequality and conservation of mass. -/
lemma smooth_close (hi : Integrable φ) (hn : ∀ x, 0 ≤ φ x) (hm : Measurable φ)
    (hb : ∀ x, |φ x| ≤ 1) (hmass : ∫ x, φ x = 1)
    (hc : ∀ᵐ x ∂volume, ContinuousAt φ x) {δ : ℝ} (hd : 0 < δ) :
    ∃ v : ℝ≥0, 0 < v ∧ (∫ x, |gaussianSmooth v φ x - φ x|) < δ := by
  let V := fun n : ℕ ↦ sqVar (1 / (n + 1 : ℝ))
  let f := fun n ↦ gaussianSmooth (V n) φ
  have hf (n : ℕ) : Integrable (f n) := smooth_int _ hi
  have hv (n : ℕ) : 0 < V n := sqVar_pos (by positivity)
  have ht : Tendsto (fun n ↦ ∫ x, |f n x - φ x| - f n x) atTop (𝓝 (∫ x, -φ x)) := by
    refine tendsto_integral_of_dominated_convergence φ
      (fun n ↦ ((((hf n).sub hi).abs).sub (hf n)).aestronglyMeasurable) hi ?_ ?_
    · intro n
      filter_upwards with x
      have hnn : 0 ≤ f n x := smooth_nn _ hn _
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (hn x)] using
        abs_abs_sub_abs_le_abs_sub (f n x - φ x) (f n x)
    filter_upwards [hc] with x hx
    have ht' : Tendsto (fun n ↦ f n x) atTop (𝓝 (φ x)) := smooth_limit hm hb hx
    simpa using ((ht'.sub_const (φ x)).abs.sub ht')
  rw [integral_neg, hmass] at ht
  obtain ⟨n, h⟩ := (ht.eventually (gt_mem_nhds (show -1 < δ - 1 by linarith))).exists
  refine ⟨V n, hv n, ?_⟩
  change (∫ x, |f n x - φ x| - f n x) < δ - 1 at h
  rw [integral_sub (f := fun x ↦ |f n x - φ x|) ((hf n).sub hi).abs (hf n),
    show ∫ x, f n x = 1 from smooth_mass (hv n).ne' hi hmass] at h
  exact (sub_lt_sub_iff_right _).mp h

lemma mix_meas (L q : ℝ) : Measurable (twoBox L q) := by
  unfold twoBox
  simp_rw [box_indicator]
  fun_prop (disch := exact measurableSet_Icc)

lemma mix_bound (hl : 1 < L) (hq : 0 < q) (hq' : q < 1) (x : ℝ) : |twoBox L q x| ≤ 1 := by
  rw [abs_of_nonneg (mix_nn (by linarith) hq hq' x)]
  have b (R : ℝ) (hr : 1 ≤ R) : uniformBox R x ≤ 1 := by
    unfold uniformBox
    split
    · exact inv_le_one_of_one_le₀ (by linarith)
    · norm_num
  unfold twoBox
  nlinarith [b L hl.le, b 1 le_rfl]

lemma mix_near (hl : 0 < L) (hq : 0 < q) (hq' : q < 1) {ε : ℝ} (he : 2 * q < ε) :
    densityNearBox (twoBox L q) ε := by
  refine ⟨mix_nn hl hq hq', mix_even L q, mix_rad hl hq hq', mix_int L q, mix_mass hl q, ?_⟩
  calc
    _ ≤ ∫ x, q * (uniformBox L x + uniformBox 1 x) := by
      apply integral_mono ((mix_int L q).sub (box_int 1)).abs
        (((box_int L).add (box_int 1)).const_mul q)
      intro x
      simp only [Pi.add_apply, Pi.sub_apply, twoBox]
      rw [abs_le]
      constructor <;> nlinarith [box_nn hl x, box_nn one_pos x]
    _ < ε := by
      rw [integral_const_mul, integral_add (box_int L) (box_int 1), box_mass hl, box_mass one_pos]
      linarith

lemma radial_of_even {f : ℝ → ℝ} (he : Function.Even f) (hs : StrictAntiOn f (Ici 0)) :
    IsRadiallyDecreasing f := by
  have e (x : ℝ) : f |x| = f x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, he x]
  intro x y hxy
  rw [← e x, ← e y]
  exact hs.antitoneOn (abs_nonneg x) (abs_nonneg y) hxy

/-- Gaussian smoothing preserves the density conditions with arbitrarily small loss. -/
lemma regularize (hl : 1 < L) (hq : 0 < q) (hq' : q < 1) {ε δ : ℝ}
    (he : 2 * q < ε / 2) (hd : 0 < δ) :
    ∃ v : ℝ≥0, 0 < v ∧
      let ψ := gaussianSmooth v (twoBox L q)
      densityNearBox ψ ε ∧ ContDiff ℝ ∞ ψ ∧ StrictAntiOn ψ (Ici 0) ∧
        (∫ x, |ψ x - twoBox L q x|) < δ := by
  have hl' : 0 < L := by linarith
  obtain ⟨hn, hev, _, hi, hm, hb⟩ := mix_near hl' hq hq' he
  obtain ⟨v, hv, hdist⟩ := smooth_close hi hn (mix_meas _ _) (mix_bound hl hq hq') hm
    (mix_cts _ _) (lt_min hd (show 0 < ε / 2 by linarith))
  obtain ⟨cd, hs⟩ := smooth_reg hl' hq hq' hv
  have even := smooth_even v hev
  have si := smooth_int v hi
  refine ⟨v, hv, ⟨smooth_nn v hn, even, radial_of_even even hs, si, smooth_mass hv.ne' hi hm,
    ?_⟩, cd, hs, (lt_min_iff.mp hdist).1⟩
  let ψ := gaussianSmooth v (twoBox L q)
  calc
    _ ≤ ∫ x, |ψ x - twoBox L q x| + |twoBox L q x - uniformBox 1 x| := by
      apply integral_mono (si.sub (box_int 1)).abs
        (((si.sub hi).abs).add (hi.sub (box_int 1)).abs)
      intro x
      exact abs_sub_le _ _ _
    _ < ε := by
      rw [integral_add (f := fun x ↦ |ψ x - twoBox L q x|)
        (g := fun x ↦ |twoBox L q x - uniformBox 1 x|) (si.sub hi).abs (hi.sub (box_int 1)).abs]
      exact (add_lt_add (lt_min_iff.mp hdist).2 hb).trans_eq (add_halves _)

end PaperLib.MeasureTheory
