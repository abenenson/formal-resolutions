module
public import SubspaceMeasurement.Signing
public import SubspaceMeasurement.Refinement

/-! # Spectral rounding of a Hermitian contraction to a reflection -/

public section
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder
namespace SubspaceMeasurement

variable {r : ℕ}

private theorem expand_diagonal (U : unitary (Mat r)) (d : Fin r → ℝ) :
    Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i ↦ (d i : ℂ))) =
      ∑ i, d i • proj U i := by
  change U.val * _ * U.valᴴ = _
  simp only [proj, ← Matrix.smul_mul _ _ U.valᴴ, ← Matrix.mul_smul U.val, ← Matrix.sum_mul,
    ← Matrix.mul_sum, Matrix.smul_single, Complex.real_smul, mul_one, sum_single_eq_diagonal]

private theorem bounds {H : Mat r} (hh : H.IsHermitian)
    (hp : 0 ≤ 1 + H) (hm : 0 ≤ 1 - H) (i : Fin r) :
    -1 ≤ hh.eigenvalues i ∧ hh.eigenvalues i ≤ 1 := by
  let U : unitary (Mat r) := hh.eigenvectorUnitary
  have hu : U.valᴴ * U.val = 1 := U.property.1
  have hd : U.valᴴ * H * U.val = diagonal (fun j ↦ (hh.eigenvalues j : ℂ)) := by
    have h := hh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have h₁ := hp.posSemidef.conjTranspose_mul_mul_same U.val
  have h₂ := hm.posSemidef.conjTranspose_mul_mul_same U.val
  rw [mul_add, add_mul, mul_one, hu, hd] at h₁
  rw [mul_sub, sub_mul, mul_one, hu, hd] at h₂
  have h₃ := (Complex.nonneg_iff.mp (h₁.diag_nonneg (i := i))).1
  have h₄ := (Complex.nonneg_iff.mp (h₂.diag_nonneg (i := i))).1
  simp at h₃ h₄
  constructor <;> linarith

/-- Round each eigenvalue to the endpoint maximizing its contribution to the
first variation. The quadratic remainder is nonnegative. -/
theorem round_reflection {ρ τ H : Mat r} (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef)
    (hh : H.IsHermitian) (hp : 0 ≤ 1 + H) (hm : 0 ≤ 1 - H) :
    ∃ R : Mat r, R.IsHermitian ∧ R * R = 1 ∧ quad ρ τ H ≤ quad ρ τ R := by
  let U : unitary (Mat r) := hh.eigenvectorUnitary
  let L := variation ρ τ H
  let s : Fin r → ℝ := fun i ↦ if 0 ≤ L (proj U i) then 1 else -1
  let D : Mat r := diagonal (fun i ↦ (s i : ℂ))
  let φ := Unitary.conjStarAlgAut ℂ (Mat r) U
  have hd : D.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ by
    simp [IsSelfAdjoint]
  have hs : D * D = 1 := by
    unfold D
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp only [s]
    split <;> simp
  have hu : (φ D).IsHermitian := by
    change star (φ D) = φ D
    rw [← map_star, show star D = D from hd]
  refine ⟨φ D, hu, by rw [← map_mul, hs, map_one], quad_le_of_variation hρ hτ hh hu ?_⟩
  have hex : H = ∑ i, hh.eigenvalues i • proj U i :=
    hh.spectral_theorem.trans (expand_diagonal U hh.eigenvalues)
  change L H ≤ L (φ D)
  rw [hex, show φ D = _ from expand_diagonal U s, map_sum, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨hl, hr⟩ := bounds hh hp hm i
  unfold s
  split
  · exact mul_le_mul_of_nonneg_right hr (by assumption)
  · exact mul_le_mul_of_nonpos_right hl (le_of_not_ge (by assumption))

/-- Round and pinch. The resulting measurement may depend on the input state. -/
theorem contraction_bound {ρ τ H : Mat r} (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef)
    (hh : H.IsHermitian) (hp : 0 ≤ 1 + H) (hm : 0 ≤ 1 - H) :
    ∃ U, quad ρ τ H + overlap τ ρ ≤ 2 * score ρ τ U := by
  obtain ⟨R, hR, hs, hq⟩ := round_reflection hρ hτ hh hp hm
  obtain ⟨U, hu⟩ := refine_pinching hρ.isHermitian hR hs
  have he := congrArg (overlap τ) hu
  simp only [overlap, mul_add, Matrix.mul_sum, trace_add, trace_sum, Complex.add_re,
    Complex.re_sum] at he
  refine ⟨U, ?_⟩
  unfold score
  simp only [quad, overlap] at hq ⊢
  linarith

end SubspaceMeasurement
