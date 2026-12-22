module
import MaximalVariation

/-! # External type checks and proof dependencies -/
open MeasureTheory Set PaperLib.MeasureTheory
open scoped ContDiff NNReal ENNReal
example : eVariationOn (collar (1 / 2)) univ = 6 := by
  exact collar_variation (half_pos one_pos) (half_lt_self one_pos)

-- The same fixed width controls the input variation and every output representative.
example : densityNearBox (twoBox 2 (3 / 256)) (1 / 32) ∧
    eVariationOn (collar (1 / 128)) univ = 6 ∧
    variationGap (twoBox 2 (3 / 256)) (1 / 128) := by
  refine ⟨mix_near ?_ ?_ ?_ ?_, collar_variation ?_ ?_, MaximalVariation.twoBox_gap⟩
  all_goals norm_num
