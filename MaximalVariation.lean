module
public import MaximalVariation.Results

/-! # Two coupled scales can increase maximal variation

The collection interface abbreviates the original definitions. The compatibility
declarations in `PaperLib.MeasureTheory` retain the upstream names and types.
-/

@[expose] public section
noncomputable section

namespace MaximalVariation

open MeasureTheory

abbrev convDilate {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E → ℝ) :=
  PaperLib.MeasureTheory.convDilate φ

abbrev IsRadiallyDecreasing {E : Type*} [Norm E] (φ : E → ℝ) :=
  PaperLib.MeasureTheory.IsRadiallyDecreasing φ

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

abbrev eConvMaximal (μ : Measure E) := PaperLib.MeasureTheory.eConvMaximal μ
abbrev convMaximal (μ : Measure E) := PaperLib.MeasureTheory.convMaximal μ
end

abbrev ConvMaximalVariationConjecture1D := PaperLib.MeasureTheory.ConvMaximalVariationConjecture1D

abbrev uniformBox := PaperLib.MeasureTheory.uniformBox
abbrev twoBox := PaperLib.MeasureTheory.twoBox
abbrev collar := PaperLib.MeasureTheory.collar
abbrev densityNearBox := PaperLib.MeasureTheory.densityNearBox
abbrev gaussianSmooth := PaperLib.MeasureTheory.gaussianSmooth
abbrev variationGap := PaperLib.MeasureTheory.variationGap

/-- The negation uses the original predicate by definitional equality. -/
theorem refutation : ¬ ConvMaximalVariationConjecture1D := by
  exact PaperLib.MeasureTheory.not_convMaximalVariationConjecture1D

alias exists_counterexample_close_to_box :=
  PaperLib.MeasureTheory.exists_counterexample_close_to_box
alias exists_essential_and_smooth_counterexample :=
  PaperLib.MeasureTheory.exists_essential_and_smooth_counterexample

/-- At radius ratio two, every representative has variation strictly above 6 + 1/384. -/
theorem twoBox_gap : variationGap (twoBox 2 (3 / 256)) (1 / 128) := by
  have s : PaperLib.MeasureTheory.Regime 2 (1 / 2) (1 / 128) (3 / 256) := by
    constructor <;> norm_num
  apply s.robust s.kernel
  norm_num

end MaximalVariation
