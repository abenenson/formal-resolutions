module
import MaximalVariation

/-! # External type checks and proof dependencies -/
open MeasureTheory Set PaperLib.MeasureTheory
open MaximalVariation (refutation twoBox_gap)
open scoped ContDiff NNReal ENNReal

-- The compatibility types must match by reduction alone, including implicit arguments.
example : @MaximalVariation.convDilate = @convDilate := rfl
example : @MaximalVariation.IsRadiallyDecreasing = @IsRadiallyDecreasing := rfl
example : @MaximalVariation.eConvMaximal = @eConvMaximal := rfl
example : @MaximalVariation.convMaximal = @convMaximal := rfl
example : MaximalVariation.ConvMaximalVariationConjecture1D =
    PaperLib.MeasureTheory.ConvMaximalVariationConjecture1D := by
  rfl
example : MaximalVariation.uniformBox = uniformBox := rfl
example : MaximalVariation.twoBox = twoBox := rfl
example : MaximalVariation.collar = collar := rfl
example : MaximalVariation.densityNearBox = densityNearBox := rfl
example : MaximalVariation.gaussianSmooth = gaussianSmooth := rfl
example : MaximalVariation.variationGap = variationGap := rfl

#check (not_convMaximalVariationConjecture1D :
    ¬ ConvMaximalVariationConjecture1D)

#check (exists_counterexample_close_to_box : ∀ (L ε : ℝ), 1 < L → 0 < ε →
    ∃ h q : ℝ, 0 < h ∧ h ≤ (1 - 1 / L) / 64 ∧ q = 3 * h / (4 * (1 - 1 / L)) ∧
      0 < q ∧ q < 1 ∧ densityNearBox (twoBox L q) ε ∧
      BoundedVariationOn (collar h) univ ∧ eVariationOn (collar h) univ = 6 ∧
      ENNReal.ofReal (6 + h / 3) <
        eVariationOn (convMaximal volume (twoBox L q) (collar h)) univ)

#check (exists_essential_and_smooth_counterexample : ∀ (L ε : ℝ), 1 < L → 0 < ε →
    ∃ h q : ℝ, ∃ v : ℝ≥0, 0 < h ∧ h ≤ (1 - 1 / L) / 64 ∧
      q = 3 * h / (4 * (1 - 1 / L)) ∧ 0 < q ∧ q < 1 ∧ 0 < v ∧
      BoundedVariationOn (collar h) univ ∧ eVariationOn (collar h) univ = 6 ∧
      densityNearBox (twoBox L q) ε ∧ variationGap (twoBox L q) h ∧
      let ψ := gaussianSmooth v (twoBox L q)
      densityNearBox ψ ε ∧ ContDiff ℝ ∞ ψ ∧ StrictAntiOn ψ (Ici 0) ∧ variationGap ψ h)

-- A concrete input with four jumps supplies a falsifiable numerical control.
#check (collar_variation (half_pos one_pos) (half_lt_self one_pos) :
    eVariationOn (collar (1 / 2)) univ = 6)

#check (refutation : ¬ PaperLib.MeasureTheory.ConvMaximalVariationConjecture1D)
#check (twoBox_gap : variationGap (twoBox 2 (3 / 256)) (1 / 128))

#print axioms MaximalVariation.refutation
#print axioms MaximalVariation.exists_counterexample_close_to_box
#print axioms MaximalVariation.exists_essential_and_smooth_counterexample
#print axioms MaximalVariation.twoBox_gap
#print axioms PaperLib.MeasureTheory.not_convMaximalVariationConjecture1D
#print axioms PaperLib.MeasureTheory.exists_counterexample_close_to_box
#print axioms PaperLib.MeasureTheory.exists_essential_and_smooth_counterexample
#print axioms PaperLib.MeasureTheory.Regime.transfer
#print axioms PaperLib.MeasureTheory.Regime.valley
#print axioms PaperLib.MeasureTheory.continuous_off_jumps
#print axioms PaperLib.MeasureTheory.collar_variation
#print axioms PaperLib.MeasureTheory.UnitKernel.finite
#print axioms PaperLib.MeasureTheory.maximal_change
#print axioms PaperLib.MeasureTheory.regularize
