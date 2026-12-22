module
import SeriesPositivity

/-! # Existence for arbitrary tails and failure at an odd first gap -/

open PowerSeries Combinatorics SeriesPositivity

theorem realExistsUnique (A B : Set ℕ) :
    ∃! c : ℕ → ℝ, thinnedExp ℝ A B * egf c = 1 := by
  let u := invOfUnit (thinnedExp ℝ A B) 1
  let c := fun n : ℕ ↦ (n.factorial : ℝ) * coeff n u
  have h : egf c = u := by
    ext n
    rw [egf, coeff_mk]
    simp [c]
    field_simp
  have hc : thinnedExp ℝ A B * egf c = 1 := by
    rw [h]
    exact mul_invOfUnit _ _ (by simp [unit_constant])
  refine ⟨c, hc, ?_⟩
  intro c' hc'
  funext n
  exact (normalization A B c' hc' n).trans (normalization A B c hc n).symm

theorem arbitraryTailWitness (m : ℕ) (hm : 1 ≤ m) (S : Set ℕ) :
    ∃ c : ℕ → ℝ, thinnedExp ℝ
      {a | Odd a ∧ (a < 2*m ∨ 2*m < a ∧ a ∈ S)}
      {b | Even b ∧ 0 < b ∧ (b < 2*m ∨ 2*m < b ∧ b ∈ S)} * egf c = 1 ∧
      c 0 = 1 ∧ ∀ n, 0 ≤ c n := by
  let A := {a | Odd a ∧ (a < 2*m ∨ 2*m < a ∧ a ∈ S)}
  let B := {b | Even b ∧ 0 < b ∧ (b < 2*m ∨ 2*m < b ∧ b ∈ S)}
  obtain ⟨c, hc⟩ := (realExistsUnique A B).exists
  refine ⟨c, hc, egsCoefficients A B m (fun _ h ↦ h.1) (fun _ h ↦ ⟨h.1,h.2.1⟩)
    ⟨by decide, Or.inl (by omega)⟩ hm ?_ ?_ c hc⟩
  · intro k hk hlt
    rcases Nat.even_or_odd k with h|h
    · exact Or.inr ⟨h,hk,Or.inl hlt⟩
    · exact Or.inl ⟨h,Or.inl hlt⟩
  · simp [A, B]

theorem negativeAtFour :
    ¬ HasNonnegCoeffs (invOfUnit (thinnedExp ℚ {1} {2}) 1) := by
  intro h
  have hz : 0 ≤ coeff 4 (invOfUnit (thinnedExp ℚ {1} {2}) 1) := h.apply_single_nonneg 4
  rw [odd_gap] at hz
  norm_num at hz

namespace SeriesPositivity.Finite
theorem cutoffContrast :
    tail 10 1 26 5 (5/11) (height 10) (rate 10) = false ∧
    tail 10 6 26 5 (5/11) (height 10) (rate 10) = true ∧
    tail 10 1 48 5 (5/11) (height 10) (rate 10) = true ∧
    tail 10 6 48 5 (5/11) (height 10) (rate 10) = true ∧
    ¬ row 10 1 5 (5/11) (height 10) (rate 10) 15 ∧
    row 10 6 5 (5/11) (height 10) (rate 10) 15 := by decide +kernel
end SeriesPositivity.Finite
