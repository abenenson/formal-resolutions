module
import SeriesPositivity

/-! # Public signatures, coefficient conventions and proof dependencies -/

open Combinatorics PowerSeries SeriesPositivity

example : ThinnedExpReciprocalConjecture ↔
    ∀ (A B : Set ℕ) (m : ℕ),
      (∀ a ∈ A, Odd a) →
      (∀ b ∈ B, Even b ∧ 0 < b) →
      1 ∈ A →
      1 ≤ m →
      (∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B) →
      2 * m ∉ A ∪ B →
      PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) :=
  Iff.rfl

open scoped Classical in
example (A B : Set ℕ) (n : ℕ) :
    coeff n (thinnedExp ℚ A B) =
      (if n = 0 then 1 else ((if n ∈ A then -1 else 0) + (if n ∈ B then 1 else 0))) /
        (n.factorial : ℚ) := by
  rw [thinnedExp, egf, coeff_mk]
  simp [div_eq_mul_inv, mul_comm]

example (f : PowerSeries ℚ) : HasNonnegCoeffs f ↔ ∀ n, 0 ≤ coeff n f :=
  ⟨fun h ↦ h.apply_single_nonneg, fun h ↦ ⟨h⟩⟩

#check (thinnedExpReciprocal : ThinnedExpReciprocalConjecture)

#check (egsCoefficients : ∀ (A B : Set ℕ) (m : ℕ),
    (∀ a ∈ A, Odd a) → (∀ b ∈ B, Even b ∧ 0 < b) →
    1 ∈ A → 1 ≤ m →
    (∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B) → 2 * m ∉ A ∪ B →
    ∀ c : ℕ → ℝ, thinnedExp ℝ A B * egf c = 1 → c 0 = 1 ∧ ∀ n, 0 ≤ c n)

#print axioms SeriesPositivity.Direct.first
#print axioms SeriesPositivity.Finite.intermediate
#print axioms SeriesPositivity.Uniform.large
#print axioms SeriesPositivity.odd_gap
#print axioms SeriesPositivity.normalization
#print axioms Combinatorics.thinnedExpReciprocal
#print axioms Combinatorics.egsCoefficients
