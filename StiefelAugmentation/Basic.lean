module
public import StiefelAugmentation.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.FinCases

/-! # Stiefel distance in column coordinates -/

@[expose] public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

/-- The ambient real coordinate space. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An ordered orthonormal family of columns, with the subspace topology. -/
abbrev Frame (n p : ℕ) := {U : Fin p → Ambient n // Orthonormal ℝ U}

variable {n p : ℕ}

-- Copyright (c) 2026 The PaperLib contributors. Apache 2.0.
-- zeroPadMatrix from google-deepmind/formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
-- PaperLib/Geometry/Riemannian/StiefelRowAugmentation.lean. Surrounding code replaced.
/-- Append zero rows to a matrix. -/
def zeroPadMatrix {n p : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (n + N)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ M i₁ j) (fun _ ↦ 0) i

/-- Append zero rows to a frame. -/
def pad (N : ℕ) (U : Frame n p) : Frame (n + N) p :=
  ⟨fun j ↦ WithLp.toLp 2 fun i ↦ zeroPadMatrix N (Matrix.of fun k l ↦ U.val l k) i j, by
    rw [orthonormal_iff_ite]
    intro i j
    have h := orthonormal_iff_ite.mp U.property i j
    simpa [PiLp.inner_apply, zeroPadMatrix, Fin.sum_univ_add] using h⟩

/-- Admissibility in (2.2)–(2.3). Outside the interval no regularity is needed. -/
structure Curve (U V : Frame n p) where
  path : ℝ → Frame n p
  start : path 0 = U
  finish : path 1 = V
  smooth : ∀ j, ContDiffOn ℝ 1 (fun t ↦ (path t).val j) (Icc 0 1)

variable {U V : Frame n p}

/-- The velocity of one column, with one-sided derivatives at the endpoints. -/
def velocity (c : Curve U V) (j : Fin p) :=
  derivWithin (fun t ↦ (c.path t).val j) (Icc 0 1)

/-- Square root of (2.1), expanding the trace by columns. -/
def speed (β : ℝ) (c : Curve U V) (t : ℝ) :=
  √((∑ j, ‖velocity c j t‖ ^ 2) -
    (1 - β) * ∑ j, ∑ i, ⟪(c.path t).val i, velocity c j t⟫ ^ 2)

/-- Integrated frame speed (2.2). -/
def length (β : ℝ) (c : Curve U V) := ∫ t in (0 : ℝ)..1, speed β c t

/-- Intrinsic distance (2.3), used on joined frames. -/
def betaDist (β : ℝ) (U V : Frame n p) := sInf (range (length (U := U) (V := V) β))

/-- Conjecture 6.2 of Mataigne, Absil and Miolane, arXiv:2408.07072v1, p. 16. -/
def RowAugmentationConjecture : Prop :=
  ∀ (n p N : ℕ), 1 ≤ p → p ≤ n → ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∀ U V : Frame n p, Joined U V → betaDist β U V = betaDist β (pad N U) (pad N V)

/-- A differentiable joining curve witnesses the component condition. -/
theorem Curve.joined (c : Curve U V) : Joined U V := by
  refine ⟨⟨⟨fun t ↦ c.path t, ?_⟩, c.start, c.finish⟩⟩
  exact continuous_induced_rng.mpr (continuous_pi fun j ↦
    continuousOn_iff_continuous_domRestrict.mp (c.smooth j).continuousOn)

/-- Every admissible curve gives an upper bound. -/
theorem betaDist_le (β : ℝ) (c : Curve U V) : betaDist β U V ≤ length β c := by
  refine csInf_le ⟨0, ?_⟩ (mem_range_self c)
  rintro _ ⟨d, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sqrt_nonneg _

theorem velocity_continuous (c : Curve U V) (j : Fin p) :
    ContinuousOn (velocity c j) (Icc 0 1) :=
  (c.smooth j).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

@[simp] theorem speed_one (c : Curve U V) (t : ℝ) :
    speed 1 c t = √(∑ j, ‖velocity c j t‖ ^ 2) := by simp [speed]

end StiefelAugmentation
