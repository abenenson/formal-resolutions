module
public import SubspaceMeasurement.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Tactic.NoncommRing

/-! # Rank-one refinement of binary pinching -/

public section
noncomputable section
open Matrix Module.End
open scoped Matrix ComplexOrder
namespace SubspaceMeasurement

variable {r : ℕ}

private theorem joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : Module.End ℂ E}
    (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hc : Commute A B)
    (hr : Module.finrank ℂ E = r) :
    ∃ b : OrthonormalBasis (Fin r) ℂ E, ∀ i, ∃ x y : ℂ,
      A (b i) = x • b i ∧ B (b i) = y • b i := by
  classical
  let f : Eigenvalues B × Eigenvalues A → ℂ × ℂ := fun i ↦ (i.1, i.2)
  have hf : Function.Injective f := by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have ho := (ha.orthogonalFamily_eigenspace_inf_eigenspace hb).comp hf
  have hi := ho.isInternal_iff.mpr (by
    rw [Submodule.orthogonal_eq_bot_iff]
    apply top_unique
    rw [← ha.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hb hc]
    refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
    by_cases hx : eigenspace A x = ⊥
    · simp [hx]
    by_cases hy : eigenspace B y = ⊥
    · simp [hy]
    let z : Eigenvalues B × Eigenvalues A := (⟨y, hy⟩, ⟨x, hx⟩)
    exact le_iSup (fun j ↦ eigenspace A (f j).2 ⊓ eigenspace B (f j).1) z)
  refine ⟨hi.subordinateOrthonormalBasis hr ho, fun i ↦ ?_⟩
  have h := hi.subordinateOrthonormalBasis_subordinate hr i ho
  exact ⟨_, _, mem_eigenspace_iff.mp h.1, mem_eigenspace_iff.mp h.2⟩

/-- The measurement resolves the identity. -/
theorem sum_proj (U : unitary (Mat r)) : ∑ i, proj U i = 1 := by
  simp only [proj, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_one, Matrix.mul_one]
  exact U.property.2

/-- Each measurement outcome is idempotent. -/
theorem proj_mul (U : unitary (Mat r)) (i : Fin r) : proj U i * proj U i = proj U i := by
  have h : U.valᴴ * U.val = 1 := U.property.1
  simp only [proj, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, h,
    ← Matrix.mul_assoc (single i i (1 : ℂ)) (single i i 1), single_mul_single_same, one_mul]

private theorem on_column (A : Mat r) (U : unitary (Mat r)) (i : Fin r) (x : ℂ)
    (h : A *ᵥ (fun j ↦ U.val j i) = x • (fun j ↦ U.val j i)) :
    A * proj U i = x • proj U i := by
  unfold proj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  congr 1
  ext j k
  by_cases hk : k = i
  · subst k
    simp only [Matrix.smul_apply, mul_single_apply_same, mul_one]
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun h j
  · simp [mul_single_apply_of_ne _ _ _ _ _ hk]

private theorem simultaneous {A B : Mat r} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Commute A B) :
    ∃ U : unitary (Mat r), ∀ i, ∃ x y : ℂ,
      A * proj U i = x • proj U i ∧ B * proj U i = y • proj U i := by
  have hc' : Commute A.toEuclideanLin B.toEuclideanLin := by
    simpa only [Commute, SemiconjBy, Module.End.mul_eq_comp, toEuclideanLin, toLpLin_mul_same] using
      congrArg (toEuclideanLin (𝕜 := ℂ)) hc.eq
  obtain ⟨b, h⟩ := joint (r := r) (isSymmetric_toEuclideanLin_iff.mpr ha)
    (isSymmetric_toEuclideanLin_iff.mpr hb) hc' (by simp)
  let e := EuclideanSpace.basisFun (Fin r) ℂ
  let U : unitary (Mat r) :=
    ⟨e.toBasis.toMatrix b.toBasis, e.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, fun i ↦ ?_⟩
  obtain ⟨x, y, hx, hy⟩ := h i
  exact ⟨x, y, on_column A U i x (congrArg (WithLp.ofLp) hx),
    on_column B U i y (congrArg (WithLp.ofLp) hy)⟩

/-- Measurement outcomes are Hermitian. -/
theorem proj_hermitian (U : unitary (Mat r)) (i : Fin r) : (proj U i).IsHermitian := by
  simp [IsHermitian, proj, Matrix.mul_assoc]

private theorem sandwich {P A : Mat r} {x : ℂ} (hp : P * P = P) (hx : A * P = x • P) :
    P * A * P = A * P := by
  rw [Matrix.mul_assoc, hx, Matrix.mul_smul, hp]

private theorem right_action {P A : Mat r} {x : ℂ} (hp : P * P = P)
    (hh : P.IsHermitian) (ha : A.IsHermitian) (hx : A * P = x • P) : P * A = x • P := by
  have h := congrArg Matrix.conjTranspose (sandwich hp hx)
  simp only [conjTranspose_mul, hh.eq, ha.eq, ← Matrix.mul_assoc] at h
  exact h.symm.trans ((sandwich hp hx).trans hx)

/-- In a common eigenbasis of the reflection and the doubled pinched state,
dephasing the input produces exactly the binary pinching (after doubling). -/
theorem refine_pinching {ρ H : Mat r} (hρ : ρ.IsHermitian) (hh : H.IsHermitian)
    (hs : H * H = 1) :
    ∃ U : unitary (Mat r), (∑ i, proj U i * ρ * proj U i) +
      (∑ i, proj U i * ρ * proj U i) = ρ + H * ρ * H := by
  let A := ρ + H * ρ * H
  have ha : A.IsHermitian := by
    simp [A, IsHermitian, hρ.eq, hh.eq, Matrix.mul_assoc]
  have hc : Commute H A := by
    change H * (ρ + H * ρ * H) = (ρ + H * ρ * H) * H
    rw [mul_add, add_mul, ← mul_assoc H (H * ρ), ← mul_assoc H H, hs,
      mul_assoc (H * ρ) H H, hs, one_mul, mul_one, add_comm]
  obtain ⟨U, hu⟩ := simultaneous hh ha hc
  refine ⟨U, ?_⟩
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, A * proj U i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨x, y, hx, hy⟩ := hu i
      have hp := proj_mul U i
      have hr := right_action hp (proj_hermitian U i) hh hx
      have he : H * (x • proj U i) = proj U i := by
        rw [← hx, ← mul_assoc, hs, one_mul]
      rw [← sandwich hp hy]
      unfold A
      rw [mul_add, add_mul, ← mul_assoc (proj U i) (H * ρ), ← mul_assoc (proj U i) H,
        hr, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        mul_assoc, mul_assoc (proj U i * ρ), ← Matrix.mul_smul, ← Matrix.mul_smul, he,
        mul_assoc (proj U i) ρ]
    _ = _ := by rw [← Matrix.mul_sum, sum_proj, mul_one]

end SubspaceMeasurement
