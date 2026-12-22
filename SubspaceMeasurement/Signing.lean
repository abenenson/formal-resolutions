module
public import SubspaceMeasurement.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-! # Deterministic signing of positive effects -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SubspaceMeasurement

variable {n r : ℕ}

/-- The compressed score contribution from a Hermitian effect. -/
def quad (ρ τ H : Mat r) : ℝ := overlap τ (H * ρ * H)

/-- Two positive semidefinite matrices have nonnegative trace pairing. -/
theorem overlap_nonneg {τ X : Mat r} (ht : τ.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ overlap τ X := by
  obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.nonneg
  unfold overlap
  rw [ha, Matrix.mul_assoc, trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same A).trace_nonneg).1

/-- Nonnegativity in every Hermitian direction, also for singular states. -/
theorem quad_nonneg {ρ τ H : Mat r} (hp : ρ.PosSemidef) (ht : τ.PosSemidef)
    (hh : H.IsHermitian) : 0 ≤ quad ρ τ H := by
  apply overlap_nonneg ht
  simpa only [hh.eq] using hp.mul_mul_conjTranspose_same H

/-- Parallelogram identity for the compressed objective. -/
theorem quad_pair (ρ τ A B : Mat r) :
    quad ρ τ (A + B) + quad ρ τ (A - B) = 2 * (quad ρ τ A + quad ρ τ B) := by
  simp only [quad, overlap, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re]
  ring

/-- Greedily choose each sign to keep at least the average of the two scores. -/
theorem signing (ρ τ : Mat r) (E : Fin n → Mat r) (hp : ∀ i, (E i).PosSemidef)
    (s : Finset (Fin n)) :
    ∃ H : Mat r, H.IsHermitian ∧ (∑ i ∈ s, E i) + H ≥ 0 ∧
      (∑ i ∈ s, E i) - H ≥ 0 ∧ ∑ i ∈ s, quad ρ τ (E i) ≤ quad ρ τ H := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [IsHermitian], by simp, by simp, by simp [quad, overlap]⟩
  | @insert i s hi ih =>
    obtain ⟨H, hh, h₁, h₂, hq⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have he := (hp i).nonneg
    have hm := (hp i).isHermitian
    have hav := quad_pair ρ τ H (E i)
    rcases le_total (quad ρ τ (H - E i)) (quad ρ τ (H + E i)) with h | h
    · refine ⟨H + E i, hh.add hm, ?_, ?_, by linarith⟩
      · convert add_nonneg (add_nonneg he he) h₁ using 1
        abel
      · convert h₂ using 1
        abel
    · refine ⟨H - E i, hh.sub hm, ?_, ?_, by linarith⟩
      · convert h₁ using 1
        abel
      · convert add_nonneg (add_nonneg he he) h₂ using 1
        abel

/-- First variation of the quadratic objective at H. -/
def variation (ρ τ H : Mat r) : Mat r →ₗ[ℝ] ℝ where
  toFun X := overlap τ (X * ρ * H + H * ρ * X)
  map_add' X Y := by
    simp only [overlap, add_mul, mul_add, trace_add, Complex.add_re]
    ring
  map_smul' c X := by
    simp [overlap, ← smul_add]

/-- A nondecreasing first variation suffices to improve the score. -/
theorem quad_le_of_variation {ρ τ H U : Mat r} (hp : ρ.PosSemidef) (ht : τ.PosSemidef)
    (hh : H.IsHermitian) (hu : U.IsHermitian)
    (hv : variation ρ τ H H ≤ variation ρ τ H U) :
    quad ρ τ H ≤ quad ρ τ U := by
  have h := quad_nonneg hp ht (hu.sub hh)
  simp only [variation, LinearMap.coe_mk, AddHom.coe_mk, quad, overlap, sub_mul, mul_sub,
    mul_add, trace_add, trace_sub, Complex.add_re, Complex.sub_re] at hv h ⊢
  linarith

end SubspaceMeasurement
