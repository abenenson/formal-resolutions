module
public import SeriesPositivity.Bridge
public import SeriesPositivity.Uniform
public import SeriesPositivity.Certificate
public import SeriesPositivity.Controls

/-! # Nonnegative reciprocals of thinned exponential series

The rational theorem and the exponential generating function statement of
Engbers–Galvin–Smyth Conjecture 1.7.
-/

public section

open PowerSeries SeriesPositivity

namespace Combinatorics

/-- Conjecture 1.7 in the rational power series formulation. -/
theorem thinnedExpReciprocal : ThinnedExpReciprocalConjecture := by
  apply of_good
  intro m hm
  by_cases h : m ≤ 4
  · exact Direct.first m hm h
  by_cases hu : m < 120
  · exact SeriesPositivity.Finite.intermediate m (by omega) hu
  exact Uniform.large (by omega)

/-- Conjecture 1.7 for the real exponential generating function coefficients,
including the value of the constant term. -/
theorem egsCoefficients (A B : Set ℕ) (m : ℕ)
    (ha : ∀ a ∈ A, Odd a) (hb : ∀ b ∈ B, Even b ∧ 0 < b)
    (h1 : 1 ∈ A) (hm : 1 ≤ m)
    (all : ∀ k, 1 ≤ k → k < 2*m → k ∈ A ∪ B) (gap : 2*m ∉ A ∪ B)
    (c : ℕ → ℝ) (hc : thinnedExp ℝ A B * egf c = 1) :
    c 0 = 1 ∧ ∀ n, 0 ≤ c n :=
  normalized A B thinnedExpReciprocal m ha hb h1 hm all gap c hc

end Combinatorics
