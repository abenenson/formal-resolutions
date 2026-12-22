module
public import DendriteTransience.Law
public import Mathlib.Probability.Independence.Integration

/-! # Independent exponential holding times -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace DendriteTransience
open DendriteTransience.Tree

local instance unit_exp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

instance clocks_prob : IsProbabilityMeasure clocks := by unfold clocks; infer_instance

lemma clock_map (i : ℕ) : clocks.map (fun e ↦ e i) = expMeasure 1 :=
  Measure.infinitePi_map_eval _ i

lemma clock_pos : ∀ᵐ e ∂clocks, ∀ i, 0 < e i := by
  refine ae_all_iff.2 fun i ↦ ?_
  have h : expMeasure 1 (Set.Iic 0) = 0 := by
    rw [← measureReal_eq_zero_iff, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp
  rw [ae_iff]
  simp only [not_lt]
  rw [← clock_map i, Measure.map_apply (measurable_pi_apply _) measurableSet_Iic] at h
  exact h

/-- Unit exponential Laplace transform at 1/u, by rescaling the density. -/
lemma laplace (u : ℝ) (hu : 0 < u) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / u))) ∂expMeasure 1 = ENNReal.ofReal (u / (u+1)) := by
  let r := 1 + 1 / u
  have hr : 0 < r := by unfold r; positivity
  have hm (a : ℝ) : Measurable (exponentialPDF a) :=
    (measurable_exponentialPDFReal a).ennreal_ofReal
  have he (x : ℝ) : exponentialPDF 1 x * ENNReal.ofReal (Real.exp (-(x/u))) =
      ENNReal.ofReal (u / (u+1)) * exponentialPDF r x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_mul, one_mul, ← Real.exp_add, ← mul_assoc,
        show u / (u + 1) * r = 1 by unfold r; field_simp, one_mul]
      congr 1
      unfold r
      ring
    simp [exponentialPDF_of_neg (lt_of_not_ge hx)]
  change ∫⁻ x, ENNReal.ofReal (Real.exp (-(x/u))) ∂volume.withDensity (exponentialPDF 1) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hm 1) (by fun_prop)]
  simp only [Pi.mul_apply, he]
  rw [lintegral_const_mul _ (hm r), lintegral_exponentialPDF_eq_one hr, mul_one]

/-- Exponentiated lower comparison for the clock sum. -/
def factor (m : ℝ) (i : ℕ) (e : ℕ → ℝ) := ENNReal.ofReal (Real.exp (-(e i / (m + i))))

@[fun_prop] lemma factor_meas (m : ℝ) (i : ℕ) : Measurable (factor m i) := by
  unfold factor
  fun_prop

lemma product_bound (m : ℝ) (hm : 0 < m) (N : ℕ) :
    (∫⁻ e, ∏ i ∈ range N, factor m i e ∂clocks) = ENNReal.ofReal (m / (m + N)) := by
  have hi : iIndepFun (factor m) clocks :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1)
      (X := fun (i : ℕ) x ↦ ENNReal.ofReal (Real.exp (-(x / (m + i)))))
      (by fun_prop)
  have h (i : ℕ) : (∫⁻ e, factor m i e ∂clocks) =
      ENNReal.ofReal ((m + i) / (m + i + 1)) := by
    rw [← laplace (m + i) (by positivity), ← clock_map i,
      lintegral_map (by fun_prop) (measurable_pi_apply i)]
    rfl
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi (factor_meas m)]
  simp_rw [h]
  induction N with
  | zero => simp [hm.ne']
  | succ n ih =>
    rw [prod_range_succ, ih, ← ENNReal.ofReal_mul (by positivity), Nat.cast_succ]
    congr 1
    field_simp
    ring

@[fun_prop] lemma jump_meas (p : Rates) (n : ℕ) : Measurable (jumpTime p n) := by
  have hr := measurable_of_countable (rate p)
  unfold jumpTime
  fun_prop

lemma compare (p : Rates) (a : Tree) (N : ℕ) (t : ℝ) (z : (ℕ → Tree) × (ℕ → ℝ))
    (hs : ∀ n, nodes (z.1 n) ≤ nodes a + n) (he : ∀ i, 0 < z.2 i)
    (ht : jumpTime p N z ≤ t) :
    1 ≤ ENNReal.ofReal (Real.exp ((p.g + p.b + p.r) * t)) *
      ∏ i ∈ range N, factor (nodes a) i z.2 := by
  let C := p.g + p.b + p.r
  have hc : 0 < C := add_pos (add_pos p.hg p.hb) p.hr
  have hm : 0 < (nodes a : ℝ) := by exact_mod_cast nodes_pos a
  have h (i : ℕ) : z.2 i / ((nodes a : ℝ) + i) ≤ C * (z.2 i / rate p (z.1 i)) := by
    obtain ⟨hr, hb⟩ := rate_bounds p (z.1 i)
    have hi : (nodes (z.1 i) : ℝ) ≤ nodes a + (i : ℝ) := by exact_mod_cast hs i
    have hl : rate p (z.1 i) ≤ C * ((nodes a : ℝ) + i) :=
      hb.trans (mul_le_mul_of_nonneg_left hi hc.le)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hr]
    nlinarith [mul_le_mul_of_nonneg_left hl (he i).le]
  have hb := (sum_le_sum (s := range N) (fun i _ ↦ h i))
  rw [← mul_sum] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left ht hc.le)
  unfold factor
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sum_neg_distrib]
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by unfold C at hh; linarith))

/-- Quantitative non-explosion at every horizon, including N = 0. -/
theorem jump_bound (p : Rates) (a : Tree) (N : ℕ) (t : ℝ) :
    ((law p a).prod clocks).real {z | jumpTime p N z ≤ t} ≤
      Real.exp ((p.g + p.b + p.r) * t) * nodes a / ((nodes a : ℝ) + N) := by
  let μ := (law p a).prod clocks
  let m := (nodes a : ℝ)
  let q := Real.exp ((p.g + p.b + p.r) * t)
  let f := fun e ↦ ∏ i ∈ range N, factor m i e
  have hf : Measurable f := by unfold f; fun_prop
  have hm : 0 < m := by unfold m; exact_mod_cast nodes_pos a
  have hq : 0 < q := Real.exp_pos _
  let A := {z | jumpTime p N z ≤ t}
  have hA : MeasurableSet A := measurableSet_le (jump_meas _ _) measurable_const
  change (μ A).toReal ≤ q * m / (m + N)
  rw [← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),
    ← lintegral_indicator_one hA]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal q * f z.2 ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (path_size p a),
        Measure.quasiMeasurePreserving_snd.ae clock_pos] with z hs he
      by_cases ht : z ∈ A
      · rw [Set.indicator_of_mem ht]
        exact compare p a N t z hs he ht
      rw [Set.indicator_of_notMem ht]
      exact zero_le
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (fun z : (ℕ → Tree) × (ℕ → ℝ) ↦ f z.2) from
        hf.comp measurable_snd),
        ← lintegral_map hf measurable_snd, show μ.map Prod.snd = clocks from
          measurePreserving_snd.map_eq,
        show (∫⁻ e, f e ∂clocks) = _ from product_bound m hm N,
        ← ENNReal.ofReal_mul hq.le, mul_div_assoc]

lemma unbounded_times (p : Rates) (a : Tree) (k : ℕ) :
    ∀ᵐ z ∂(law p a).prod clocks, ∃ N, k < jumpTime p N z := by
  let μ := (law p a).prod clocks
  let A := {z | ¬∃ N, (k : ℝ) < jumpTime p N z}
  let q := Real.exp ((p.g + p.b + p.r) * k) * nodes a
  have hl : Tendsto (fun N : ℕ ↦ q / ((nodes a : ℝ) + N)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ ↦
      le_add_of_nonneg_left (Nat.cast_nonneg _)) tendsto_natCast_atTop_atTop)
  rw [ae_iff]
  change μ A = 0
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hl (Eventually.of_forall fun N ↦ ?_)
  refine le_trans (measureReal_mono ?_) (jump_bound p a N k)
  exact fun z hz ↦ le_of_not_gt fun h ↦ hz ⟨N, h⟩

/-- Almost surely the holds are strictly positive and their sum diverges. -/
theorem conservative (p : Rates) (a : Tree) : Conservative p a (law p a) := by
  refine ⟨inferInstance, fun N t _ ↦ jump_bound p a N t, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae clock_pos,
    ae_all_iff.2 (unbounded_times p a)] with z he h
  have hs : StrictMono (fun N ↦ jumpTime p N z) := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [jumpTime, sum_range_succ]
    exact lt_add_of_pos_right _ (div_pos (he n) (rate_bounds p _).1)
  refine ⟨hs, tendsto_atTop_atTop_of_monotone hs.monotone (fun t ↦ ?_)⟩
  obtain ⟨k, hk⟩ := exists_nat_gt t
  obtain ⟨n, hn⟩ := h k
  exact ⟨n, (hk.trans hn).le⟩
