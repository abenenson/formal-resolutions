module
import SubspaceMeasurement

/-! # Concrete inputs for the comparison and ratio -/

open SubspaceMeasurement Matrix
open scoped Matrix ComplexOrder

-- A genuinely mixed input in a proper subspace. Its support optimum is exactly 1/2.
example : ∃ (V : Matrix (Fin 3) (Fin 2) ℂ) (ρ : Mat 2),
    Vᴴ * V = 1 ∧ State ρ ∧ ρ.rank = 2 ∧ State (liftState V ρ) ∧
    optimum ρ ρ = 1 / 2 ∧ optimum (liftState V ρ) (liftState V ρ) ≤ 1 / 2 := by
  obtain ⟨V, hv⟩ := inclusion (by decide : 2 ≤ 3)
  let ρ : Mat 2 := (1 / 2 : ℂ) • (1 : Mat 2)
  have hρ : State ρ := by
    have hc : (0 : ℂ) ≤ 1 / 2 := by simp
    refine ⟨PosSemidef.one.smul hc, ?_⟩
    norm_num [ρ]
  have hr : ρ.rank = 2 := by
    unfold ρ
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
    simp
  have hl : State (liftState V ρ) := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same V, ?_⟩
    rw [liftState, trace_mul_cycle, hv, one_mul, hρ.2]
  have ho : overlap ρ ρ = 1 / 2 := by norm_num [overlap, ρ]
  have hb : optimum ρ ρ = 1 / 2 := by
    obtain ⟨U, hu, -⟩ := optimum_attained ρ ρ
    have he : (∑ i, proj U i * ρ * proj U i) = ρ := by
      simp [ρ, proj_mul, ← Finset.smul_sum, sum_proj]
    rw [← hu, ← ho]
    unfold score overlap
    conv_rhs => arg 1; arg 1; arg 2; rw [← he]
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  exact ⟨V, ρ, hv, hρ, hr, hl, hb, by linarith [optimum_add_overlap_le V hv ρ ρ hρ hρ]⟩

-- The ratio has a positive denominator even when the unmeasured overlap vanishes.
example : ∃ ρ τ : Mat 2, State ρ ∧ State τ ∧ overlap τ ρ = 0 ∧ 0 < optimum ρ τ := by
  have hρ := coordinate_state (0 : Fin 2)
  have hτ := coordinate_state (1 : Fin 2)
  exact ⟨_, _, hρ, hτ, by simp [overlap, single_mul_single_of_ne], optimum_pos _ _ hρ hτ⟩

-- One-dimensional support is included in the rank-dependent estimate.
example (n : ℕ) (hn : 1 ≤ n) : ratio n 1 ≤ 1 := by
  exact (ratio_le_rank n 1 le_rfl hn).trans (by norm_num)
