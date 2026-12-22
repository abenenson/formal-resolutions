module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the PaperLib conjecture: The PaperLib contributors.
Adapted from google-deepmind/formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Combinatorics/Analytic/ThinnedExp.lean.
Imports replaced, conjecture retained verbatim. Normalization proofs added below.
-/
public import SeriesPositivity.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat

/-! # The rational formulation and the exponential normalization -/

@[expose] public section
open PowerSeries

namespace Combinatorics

/-- Engbers–Galvin–Smyth Conjecture 1.7 in the rational formulation of
PaperLib, ThinnedExp.lean, lines 510–518. -/
def ThinnedExpReciprocalConjecture : Prop :=
  ∀ (A B : Set ℕ) (m : ℕ),
    (∀ a ∈ A, Odd a) →
    (∀ b ∈ B, Even b ∧ 0 < b) →
    1 ∈ A →
    1 ≤ m →
    (∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B) →
    2 * m ∉ A ∪ B →
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1)

end Combinatorics

namespace SeriesPositivity

variable (A B : Set ℕ)

theorem unit_constant (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (thinnedExp R A B) = 1 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, thinnedExp, egf, coeff_mk]
  simp

theorem rational_to_real :
    PowerSeries.map (algebraMap ℚ ℝ) (thinnedExp ℚ A B) = thinnedExp ℝ A B := by
  classical
  ext i
  rw [coeff_map, thinnedExp, egf, coeff_mk, thinnedExp, egf, coeff_mk]
  split_ifs <;> simp

/-- Every inverse series in the exponential normalization has these coefficients. -/
theorem normalization (c : ℕ → ℝ) (hc : thinnedExp ℝ A B * egf c = 1) (n : ℕ) :
    c n = n.factorial * (coeff n (invOfUnit (thinnedExp ℚ A B) 1) : ℚ) := by
  let u := PowerSeries.map (algebraMap ℚ ℝ) (invOfUnit (thinnedExp ℚ A B) 1)
  have hu : thinnedExp ℝ A B * u = 1 := by
    unfold u
    rw [← rational_to_real, ← map_mul, mul_invOfUnit _ _ (by simp [unit_constant]), map_one]
  have he : egf c = u := by
    calc
      egf c = (thinnedExp ℝ A B * u) * egf c := by rw [hu, one_mul]
      _ = u := by rw [mul_comm _ u, mul_assoc, hc, mul_one]
  have h := congrArg (coeff n) he
  unfold u at h
  rw [egf, coeff_mk, coeff_map] at h
  simp at h
  rw [← h]
  field_simp

/-- From the rational conjecture to the coefficients used in the paper. -/
theorem normalized (proof : Combinatorics.ThinnedExpReciprocalConjecture)
    (m : ℕ) (ha : ∀ a ∈ A, Odd a) (hb : ∀ b ∈ B, Even b ∧ 0 < b)
    (h1 : 1 ∈ A) (hm : 1 ≤ m) (all : ∀ k, 1 ≤ k → k < 2*m → k ∈ A ∪ B)
    (gap : 2*m ∉ A ∪ B) (c : ℕ → ℝ) (hc : thinnedExp ℝ A B * egf c = 1) :
    c 0 = 1 ∧ ∀ n, 0 ≤ c n := by
  constructor
  · rw [normalization _ _ _ hc]
    simp
  intro n
  have h : 0 ≤ coeff n (invOfUnit (thinnedExp ℚ A B) 1) :=
    (proof A B m ha hb h1 hm all gap).apply_single_nonneg n
  rw [normalization _ _ _ hc]
  positivity

theorem of_good (good : ∀ m : ℕ, 1 ≤ m → Good (2*m)) :
    Combinatorics.ThinnedExpReciprocalConjecture := by
  intro A B m ha hb _ hm all gap
  exact ⟨reduce ha hb (by omega) all gap (good m hm)⟩
