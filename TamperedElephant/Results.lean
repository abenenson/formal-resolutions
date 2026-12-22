module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TamperedElephant.Mixture
public import TamperedElephant.Symmetry
public import TamperedElephant.Envelope

/-! # Three failures of classical scaling in Problem 1.13 -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

/-- Both inclusions of Definition 1.1 and the two chain updates (1.5)–(1.6). -/
theorem repaired (n : ℕ) :
    keep 0 ∧ 0 ∉ nested n ∧ nested n ⊆ range n ∧ nested n ⊆ nested (n + 1) ∧
    range n \ nested n ⊆ range (n + 1) \ nested (n + 1) ∧
    (keep n → nested (n + 1) = nested n ∧
      range (n + 1) \ nested (n + 1) = insert n (range n \ nested n)) ∧
    (¬keep n → nested (n + 1) = insert n (nested n) ∧
      range (n + 1) \ nested (n + 1) = range n \ nested n) := by
  refine ⟨.inl rfl, by simp [mem_nested, keep], nested_sub n, nested_mono (Nat.le_succ n),
    ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_sdiff, mem_range, mem_nested] at *
    grind
  · intro h
    refine ⟨retention n h, ?_⟩
    ext i
    simp only [Finset.mem_sdiff, mem_insert, mem_range, mem_nested]
    grind
  · intro h
    refine ⟨deletion n h, ?_⟩
    ext i
    simp only [Finset.mem_sdiff, mem_range, mem_nested]
    grind

/-- Trivial size on every outcome of the exogenous coin. -/
theorem sparse_branch (b : Bool) : Sparse (branch b) := by
  cases b
  · simp [Sparse, branch]
  · exact nested_sparse

/-- A. The deterministic nested mask forces a superdiffusive mean. -/
theorem drift (t : ℕ) :
    ((t : ℝ) ^ 3 - 1) / 4 ≤ ∫ w, S nested (time t) w ∂law half high := by
  by_cases ht : 2 ≤ t
  · change _ ≤ mean nested (time t)
    linarith [strong_drift ht]
  refine le_trans ?_ (mean_nonneg (time t))
  interval_cases t <;> norm_num

/-- The probability below half the stated drift bound vanishes. -/
theorem escape :
    Tendsto (fun t : ℕ ↦ (law half high).real
      {w | S nested (time t) w < ((t : ℝ) ^ 3 - 1) / 8}) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small_tail
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  exact (eventually_ge_atTop 2).mono lower_tail

/-- Every fixed upper cutoff on the raw diffusive scale loses all mass. -/
theorem raw (R : ℝ) (hR : 0 < R) :
    Tendsto (fun t ↦ (law half high).real
      {w | S nested (time t) w < R * Real.sqrt (time t)}) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds escape
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  filter_upwards [large_radius R hR, eventually_ge_atTop 2] with t ht h
  have a : (8 : ℝ) ≤ (t : ℝ) ^ 3 := by
    exact_mod_cast (show 2 ^ 3 ≤ t ^ 3 from Nat.pow_le_pow_left h 3)
  exact measureReal_mono fun w hw ↦
    lt_of_lt_of_le (show S nested (time t) w < _ from hw) (by linarith)

/-- B. Quantitative separation under the joint law for an arbitrary deterministic center. -/
theorem separation (a : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t) :
    (1 - 512 / (t : ℝ) ^ 2) / 2 ≤ joint.real
      {z | (t : ℝ) ^ 3 / 16 ≤ |switched (time t) z - a (time t)|} := by
  by_cases h : 2 ≤ t
  · exact branch_bound (a (time t)) t h
  have : t = 1 := by omega
  subst t
  exact le_trans (by norm_num : (1 - 512 / (↑(1 : ℕ) : ℝ) ^ 2) / 2 ≤ 0) measureReal_nonneg

/-- Even after deterministic translation at least half the mass escapes every fixed radius. -/
theorem centers (a : ℕ → ℝ) (R : ℝ) (hR : 0 < R) :
    1 / 2 ≤ liminf (fun t ↦ joint.real
      {z | R * Real.sqrt (time t) ≤ |switched (time t) z - a (time t)|}) atTop := by
  have h : Tendsto (fun t : ℕ ↦ (1 - 512 / (t : ℝ) ^ 2) / 2) atTop (nhds (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub small_tail).div_const 2
  rw [← h.liminf_eq]
  refine liminf_le_liminf ?_ h.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_le _ (x := 1) (fun _ ↦ measureReal_le_one))
  filter_upwards [large_radius R hR, eventually_ge_atTop 1] with t ht ht'
  exact (separation a t ht').trans (measureReal_mono fun _ hz ↦ ht.trans hz)

/-- The critical schedule is always proper and has density zero. -/
theorem proper : Sparse front ∧ ∀ n, 1 ≤ n → front n ⊂ range n := by
  refine ⟨prefix_sparse, fun n hn ↦ ?_⟩
  exact ⟨range_mono (depth_lt hn).le, fun h ↦
    (not_lt_of_ge (range_subset_range.mp h)) (depth_lt hn)⟩

/-- C. Exact global reversal gives zero mean at every time. -/
theorem unbiased (n : ℕ) : (∫ w, S front n w ∂law high half) = 0 := by
  exact symmetric_mean front high n

/-- Finite mean-square bound at the classical critical scale. -/
theorem critical (n : ℕ) (hn : 2 ≤ n) : energy n ≤ 3 * scale n / Real.log n := by
  rw [energy_eq hn]
  exact div_le_div_of_nonneg_right (v_bound (by omega))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

/-- Collapse in mean square at the classical critical scale. -/
theorem collapse : Tendsto energy atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds envelope_zero
  · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact (eventually_ge_atTop 2).mono critical

/-- The critical normalized laws converge to the point mass at zero. -/
theorem point_mass :
    TendstoInDistribution (fun n w ↦ S front n w / Real.sqrt (n * Real.log n)) atTop
      (fun _ : Ω ↦ (0 : ℝ)) (fun _ ↦ law high half) (law high half) := by
  let Z := fun (n : ℕ) w ↦ S front n w / Real.sqrt (n * Real.log n)
  have hz (n : ℕ) : Past n (Z n) := by
    intro w v h
    exact congrArg (· / Real.sqrt (n * Real.log n)) (past_S front le_rfl w v h)
  suffices h : TendstoInMeasure (law high half) Z atTop (fun _ ↦ 0) from
    h.tendstoInDistribution fun n ↦ (hz n).meas.aemeasurable
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h : Tendsto (fun n ↦ energy n / ε ^ 2) atTop (nhds 0) := by
    simpa using collapse.div_const (ε ^ 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  refine Eventually.of_forall fun n ↦ ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hz n).sq.int _) _)
  intro w hw
  change ε ^ 2 ≤ Z n w ^ 2
  rw [sq_le_sq, abs_of_pos hε]
  simpa only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] using hw

end TamperedElephant
