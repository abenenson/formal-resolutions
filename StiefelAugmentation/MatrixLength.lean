module
public import StiefelAugmentation.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Equality with the ambient matrix integral -/

public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

open scoped Matrix Matrix.Norms.Frobenius

/-
Copyright (c) 2026 The PaperLib contributors. Released under Apache 2.0.
From google-deepmind/formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Geometry/Riemannian/StiefelBetaMetric.lean.
betaAmbientBilin and betaCurveLength retain the original definitions. The private
outerQuadBilin helper takes its first two matrices as ordinary arguments.
Imports and namespace changed. The comparison in column coordinates follows.
-/
private def frobTraceBilin (ι : Type*) [Fintype ι] (p : ℕ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Δ₂ ↦ (Δ₁ᵀ * Δ₂).trace
          map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_smul, Matrix.smul_mul] }

private def outerQuadBilin (ι : Type*) [Fintype ι] (p : ℕ) (M₁ M₂ : Matrix ι (Fin p) ℝ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Δ₂ ↦ (Δ₁ᵀ * (M₁ * M₂ᵀ) * Δ₂).trace
          map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_smul, Matrix.smul_mul] }

@[simp]
private lemma frobTraceBilin_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    frobTraceBilin ι p Δ₁ Δ₂ = (Δ₁ᵀ * Δ₂).trace := rfl

@[simp]
private lemma outerQuadBilin_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (M₁ M₂ Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    outerQuadBilin ι p M₁ M₂ Δ₁ Δ₂ = (Δ₁ᵀ * (M₁ * M₂ᵀ) * Δ₂).trace := rfl

/-- Ambient symmetric bilinear form
$B_\beta(M)(\Delta_1, \Delta_2) = \mathrm{tr}(\Delta_1^\top (I - (1 - \beta) M M^\top) \Delta_2)$
generating the Stiefel $\beta$-metric family. -/
def betaAmbientBilin (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (M : Matrix ι (Fin p) ℝ) : Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  frobTraceBilin ι p - (1 - β) • outerQuadBilin ι p M M

/-- Ambient interval-integral arc-length functional
$\int_0^1 \sqrt{B_\beta(\gamma(t))(\gamma'(t), \gamma'(t))}\,dt$ for matrix curves on $[0, 1]$. -/
def betaCurveLength (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (γ : ℝ → Matrix ι (Fin p) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, √(betaAmbientBilin ι p β (γ t) (deriv γ t) (deriv γ t))

variable {n p : ℕ} {U V : Frame n p}

/-- Put the columns of a frame or its velocity in matrix form. -/
def asMatrix : (Fin p → Ambient n) →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Matrix.of fun i j ↦ u j i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

lemma asMatrix_apply (a : Fin p → Ambient n) (i : Fin n) (j : Fin p) :
    asMatrix a i j = a j i := by rfl

private lemma gram (a b : Fin p → Ambient n) (i j : Fin p) :
    ((asMatrix a)ᵀ * asMatrix b) i j = ⟪a i, b j⟫ := by
  simp [asMatrix_apply, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma squares (D : Matrix (Fin n) (Fin p) ℝ) :
    (Dᵀ * D).trace = ∑ j, ∑ i, (D i j) ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- The matrix integrand is the trace in equation (2.1). -/
theorem trace_form (β : ℝ) (M D : Matrix (Fin n) (Fin p) ℝ) :
    betaAmbientBilin (Fin n) p β M D D =
      (Dᵀ * (1 - (1 - β) • (M * Mᵀ)) * D).trace := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul]
  rfl

/-- The expanded speed agrees with the trace form for every parameter. -/
theorem matrix_speed (c : Curve U V) (β t : ℝ) :
    let M := asMatrix (c.path t).val
    let D := asMatrix (fun j ↦ velocity c j t)
    speed β c t = √(betaAmbientBilin (Fin n) p β M D D) := by
  intro M D
  have e : Dᵀ * (M * Mᵀ) * D = (Mᵀ * D)ᵀ * (Mᵀ * D) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have f : (Dᵀ * D).trace = ∑ j, ‖velocity c j t‖ ^ 2 := by
    simp [D, Matrix.trace, gram]
  simp only [betaAmbientBilin, sub_apply, smul_apply,
    frobTraceBilin_apply, outerQuadBilin_apply, smul_eq_mul, e, f, squares (Mᵀ * D)]
  simp only [M, D, gram, speed]

/-- Interior derivatives give the same integral. Neither endpoint value affects length. -/
theorem matrix_length (c : Curve U V) (β : ℝ) :
    length β c = betaCurveLength (Fin n) p β (fun t ↦ asMatrix (c.path t).val) := by
  unfold length betaCurveLength
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have d : HasDerivAt (fun t ↦ (c.path t).val) (fun j ↦ velocity c j t) t := by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have h := (c.smooth j).differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)
    exact h.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have e := (asMatrix.hasFDerivAt.comp_hasDerivAt t d).deriv
  simp only [Function.comp_def] at e
  dsimp only
  erw [e]
  exact matrix_speed c β t

/-- The distance takes the infimum of the matrix path integrals over all C¹ frame paths. -/
theorem betaDist_matrix (β : ℝ) (U V : Frame n p) :
    betaDist β U V = sInf (range fun c : Curve U V ↦
      betaCurveLength (Fin n) p β (fun t ↦ asMatrix (c.path t).val)) := by
  have e : (length β : Curve U V → ℝ) = fun c ↦
      betaCurveLength (Fin n) p β (fun t ↦ asMatrix (c.path t).val) :=
    funext fun c ↦ matrix_length c β
  rw [betaDist, e]

end StiefelAugmentation
