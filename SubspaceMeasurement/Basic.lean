module
public import Mathlib.Analysis.Matrix.PosDef

/-! # States, projective measurements and the subspace ratio

Coordinate formulation of Senen-Cerda, arXiv:2412.12413v1, (10)–(13) and (20).
A unitary matrix lists an ordered orthonormal basis in its columns.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace SubspaceMeasurement

/-- Complex matrices on a space of dimension r. -/
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

/-- Mixed states, including singular states. -/
def State {r : ℕ} (ρ : Mat r) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Inclusion of a support state along the columns of V. -/
def liftState {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℂ) (ρ : Mat r) : Mat n :=
  V * ρ * Vᴴ

/-- Project onto the line spanned by column i of the measurement basis. -/
def proj {r : ℕ} (U : unitary (Mat r)) (i : Fin r) : Mat r :=
  U.val * single i i 1 * U.valᴴ

/-- Real trace pairing. -/
def overlap {r : ℕ} (τ X : Mat r) : ℝ := (τ * X).trace.re

/-- Nonselective projective score, summed over all outcomes. -/
def score {r : ℕ} (ρ τ : Mat r) (U : unitary (Mat r)) : ℝ :=
  ∑ i, overlap τ (proj U i * ρ * proj U i)

/-- Best score over all complete rank-one projective measurements. -/
def optimum {r : ℕ} (ρ τ : Mat r) : ℝ := ⨆ U, score ρ τ U

/-- Worst ambient-to-support ratio over all isometric embeddings and pairs of states. -/
def ratio (n r : ℕ) : ℝ :=
  sSup {x | ∃ (V : Matrix (Fin n) (Fin r) ℂ) (ρ τ : Mat r),
    Vᴴ * V = 1 ∧ State ρ ∧ State τ ∧
    x = optimum (liftState V ρ) (liftState V τ) / optimum ρ τ}

end SubspaceMeasurement
