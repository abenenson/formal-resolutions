module
public import Mathlib.MeasureTheory.Measure.Tight
public import TamperedElephant.Results

/-! # Failure of tightness for the two diffusive normalizations -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

private lemma tight_radius {W : Type} [MeasurableSpace W] (μ : Measure W)
    [IsProbabilityMeasure μ] (f : ℕ → W → ℝ) (hf : ∀ n, Measurable (f n))
    (h : IsTightMeasureSet (Set.range fun n : ℕ ↦ μ.map (fun w ↦ f n w / Real.sqrt n))) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, 0 < n → μ.real {w | R * Real.sqrt n ≤ |f n w|} ≤ 1 / 4 := by
  obtain ⟨K, hK, hk⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h
    (ENNReal.ofReal (1 / 4)) (by positivity)
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro n hn
  let g := fun w ↦ f n w / Real.sqrt n
  have hg : Measurable g := (hf n).div_const _
  have a := hk (μ.map g) ⟨n, rfl⟩
  have b : (μ.map g).real Kᶜ ≤ 1 / 4 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top a
  rw [map_measureReal_apply hg hK.measurableSet.compl] at b
  refine le_trans (measureReal_mono ?_) b
  intro w hw hmem
  have k : |g w| ≤ C := hC _ hmem
  rw [show g w = f n w / Real.sqrt n from rfl, abs_div,
    abs_of_pos (by positivity : 0 < Real.sqrt n),
    div_le_iff₀ (by positivity)] at k
  exact (not_le_of_gt (mul_lt_mul_of_pos_right
    (show C < |C| + 1 by linarith [le_abs_self C]) (by positivity : 0 < Real.sqrt n)))
    (le_trans hw k)

/-- The raw diffusive marginals fail the compact containment criterion. -/
theorem raw_not_tight :
    ¬IsTightMeasureSet (Set.range fun n : ℕ ↦
      (law half high).map (fun w ↦ S nested n w / Real.sqrt n)) := by
  intro h
  obtain ⟨R, hR, hr⟩ := tight_radius (law half high) (S nested)
    (fun n ↦ (past_S _ (le_refl n)).meas) h
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop 1).and
    ((raw R hR).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  let E := {w | S nested (time t) w < R * Real.sqrt (time t)}
  have he : MeasurableSet E := measurableSet_lt (past_S _ (le_refl _)).meas measurable_const
  have k : (law half high).real Eᶜ ≤ 1 / 4 := by
    refine le_trans (measureReal_mono ?_) (hr (time t) (by unfold time; positivity))
    intro w hw
    change ¬ S nested (time t) w < R * Real.sqrt (time t) at hw
    exact (le_of_not_gt hw).trans (le_abs_self _)
  rw [probReal_compl_eq_one_sub he] at k
  change (law half high).real E < 1 / 2 at hsmall
  linarith

/-- No deterministic centering restores tightness under the joint law. -/
theorem centered_not_tight (a : ℕ → ℝ) :
    ¬IsTightMeasureSet (Set.range fun n : ℕ ↦
      joint.map (fun z ↦ (switched n z - a n) / Real.sqrt n)) := by
  intro h
  have hm (n : ℕ) : Measurable (switched n) :=
    measurable_from_prod_countable_right fun b ↦ (past_S (branch b) (le_refl n)).meas
  obtain ⟨R, hR, hr⟩ := tight_radius joint (fun n z ↦ switched n z - a n)
    (fun n ↦ (hm n).sub_const _) h
  obtain ⟨t, ht, hbig, hsmall⟩ := ((eventually_ge_atTop 1).and ((large_radius R hR).and
    (small_tail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  have k := (separation a t ht).trans ((measureReal_mono
    (fun _ hz ↦ hbig.trans hz)).trans (hr (time t) (by unfold time; positivity)))
  change 512 / (t : ℝ) ^ 2 < 1 / 2 at hsmall
  linarith

end TamperedElephant
