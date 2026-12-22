module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the five PaperLib definitions: The PaperLib contributors.
Adapted from google-deepmind/formal-papers 73c76b4ba5589d4214cc55baeacc7d3984d29c86,
PaperLib/Analysis/HarmonicAnalysis/ConvMaximal/{Basic,LayerCake}.lean.
Imports replaced, definitions regrouped. Witness definitions added below.
-/
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-! # Convolution maximal variation and the two-box family -/
@[expose] public section
open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Mass-preserving dilation for positive scales in finite dimension. -/
noncomputable def convDilate (φ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • x)
end

section
variable {E : Type*}
/-- Larger norms give smaller or equal values. -/
def IsRadiallyDecreasing [Norm E] (φ : E → ℝ) : Prop :=
  ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
/-- Extended nonnegative supremum over all positive real dilations. -/
noncomputable def eConvMaximal (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t.1 (x - y)) ∂μ

/-- Real projection of the extended operator. See UnitKernel.finite for our inputs. -/
noncomputable def convMaximal (μ : Measure E) (φ : E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (eConvMaximal μ φ f x).toReal
end

/-- The universal constant-one inequality of Carneiro and Weigt. -/
def ConvMaximalVariationConjecture1D : Prop :=
  ∀ (φ : ℝ → ℝ), (∀ x, 0 ≤ φ x) → IsRadiallyDecreasing φ → Integrable φ volume →
    ∫ x, φ x = 1 → ∀ (f : ℝ → ℝ), BoundedVariationOn f univ →
      eVariationOn (convMaximal volume φ f) univ ≤ eVariationOn f univ

/-- Uniform probability density on the closed interval of positive radius R. -/
noncomputable def uniformBox (R x : ℝ) : ℝ :=
  if |x| ≤ R then (2 * R)⁻¹ else 0

/-- Mixture of two concentric boxes, dilated together by the maximal operator. -/
noncomputable def twoBox (L q x : ℝ) : ℝ :=
  (1 - q) * uniformBox 1 x + q * uniformBox L x

/-- A unit plateau bordered by two collars of height two and width h. -/
noncomputable def collar (h x : ℝ) : ℝ :=
  if |x| ≤ 1 - h then 1 else if |x| ≤ 1 then 2 else 0

/-- Even radial probability density within strict L1 distance ε of the unit box. -/
def densityNearBox (φ : ℝ → ℝ) (ε : ℝ) : Prop :=
  (∀ x, 0 ≤ φ x) ∧ Function.Even φ ∧ IsRadiallyDecreasing φ ∧
  Integrable φ volume ∧ (∫ x, φ x) = 1 ∧ (∫ x, |φ x - uniformBox 1 x|) < ε

/-- Convolution with a centered Gaussian of variance v. -/
noncomputable def gaussianSmooth (v : ℝ≥0) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, φ y * ProbabilityTheory.gaussianPDFReal 0 v (x - y)

/-- Strict excess for every Lebesgue representative of the maximal output. -/
def variationGap (φ : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, g =ᵐ[volume] convMaximal volume φ (collar h) →
    ENNReal.ofReal (6 + h / 3) < eVariationOn g univ
end PaperLib.MeasureTheory
