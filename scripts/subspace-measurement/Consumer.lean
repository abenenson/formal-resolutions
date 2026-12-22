module
import SubspaceMeasurement

/-! # Public contracts and proof dependencies -/

open SubspaceMeasurement
open scoped Matrix

#check (@optimum_attained : ∀ {r : ℕ} (ρ τ : Mat r),
    ∃ U, score ρ τ U = optimum ρ τ ∧ ∀ W, score ρ τ W ≤ score ρ τ U)

#check (@optimum_add_overlap_le : ∀ {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℂ),
    Vᴴ * V = 1 → ∀ ρ τ : Mat r, State ρ → State τ →
    optimum (liftState V ρ) (liftState V τ) + overlap τ ρ ≤ 2 * optimum ρ τ)

#check (ratio_le_two : ∀ n r : ℕ, 1 ≤ r → r ≤ n → ratio n r ≤ 2)

#check (conjecture_five :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n → ratio n r ≤ C)

#check (@optimum_pos : ∀ {r : ℕ} (ρ τ : Mat r), State ρ → State τ → 0 < optimum ρ τ)

#check (ratio_le_rank : ∀ n r : ℕ, 1 ≤ r → r ≤ n →
    ratio n r ≤ 2 - 2 / ((r : ℝ) ^ 2 + 1))

#print axioms SubspaceMeasurement.optimum_attained
#print axioms SubspaceMeasurement.optimum_add_overlap_le
#print axioms SubspaceMeasurement.ratio_le_two
#print axioms SubspaceMeasurement.conjecture_five
#print axioms SubspaceMeasurement.optimum_pos
#print axioms SubspaceMeasurement.ratio_le_rank
