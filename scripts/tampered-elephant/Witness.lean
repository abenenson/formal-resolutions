module
import TamperedElephant

/-! # Product-law witnesses and a false strengthening at the first observation time -/

open TamperedElephant MeasureTheory ProbabilityTheory Finset Filter

-- A fresh negative copy sign reverses the first step, regardless of the innovation.
example : ∃ w, X nested w 0 = 1 ∧ X nested w 1 = -1 ∧ S nested 2 w = 0 := by
  let w : Ω := fun _ ↦ ((0, false), true)
  have h : X nested w 0 = 1 := by rw [X.eq_1]; rfl
  have k : X nested w 1 = -1 := by
    rw [X.eq_2]
    change (if 0 ∈ nested 1 then sign true else sign false * X nested w 0) = -1
    simp [h, sign, mem_nested, keep]
  exact ⟨w, h, k, by rw [S_succ, S_succ, h, k]; simp [S]⟩

-- Both schedule choices have positive probability and satisfy the density hypothesis.
example (b : Bool) : 0 < joint.real ({b} ×ˢ Set.univ) ∧ Sparse (branch b) := by
  refine ⟨?_, sparse_branch b⟩
  rw [joint, measureReal_prod_prod, bernoulliMeasure_real_apply _ (measurableSet_singleton b)]
  cases b <;> norm_num [half]

-- The nested branch really tampers, and bias on that branch changes the conditional mean.
example : 0 < (nested 16).card ∧ mean (branch false) 32 < mean (branch true) 32 := by
  have e := nested_size (show 1 ≤ 16 by decide)
  have a : countAt 16 = 8 := fourth 2
  refine ⟨by omega, ?_⟩
  rw [zero_mean]
  exact lt_of_lt_of_le (by norm_num) (strong_drift (show 2 ≤ 2 by decide))

-- A negative control for the drift mutation, proved directly at t = 1.
example : ¬(∀ t : ℕ, ((t : ℝ) ^ 3 - 0) / 4 ≤ ∫ w, S nested (time t) w ∂law half high) := by
  intro h
  have a : (1 : ℝ) / 4 ≤ mean nested 2 := by simpa [time, mean] using h 1
  rw [mean_step 1 (nested_sub 1), mean_step 0 (nested_sub 0)] at a
  unfold bias at a
  rw [retention 0 (.inl rfl)] at a
  norm_num [mean, S, nested] at a

-- The proper critical schedule starts empty but hits a nonempty prefix at time four.
example : front 3 = ∅ ∧ 0 ∈ front 4 ∧ front 4 ⊂ range 4 := by
  refine ⟨by simp [front, depth], mem_range.mpr ?_, proper.2 _ (by decide)⟩
  have h := depth_lower (show 4 ≤ 4 by decide)
  by_contra! he
  rw [show depth 4 = 0 by omega] at h
  norm_num at h

#check (point_mass :
  TendstoInDistribution (fun n w ↦ S front n w / Real.sqrt (n * Real.log n)) atTop
    (fun _ : Ω ↦ (0 : ℝ)) (fun _ ↦ law high half) (law high half))
