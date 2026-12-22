module
public import MaximalVariation.Transfer

/-! # Failure of the universal maximal variation conjecture -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff
namespace PaperLib.MeasureTheory

/-- Every fixed ratio gives a step density and its strictly decreasing Gaussian
regularization, both with the same strict lower bound for every representative. -/
theorem exists_essential_and_smooth_counterexample (L ε : ℝ) (hL : 1 < L) (hε : 0 < ε) :
    ∃ h q : ℝ, ∃ v : ℝ≥0, 0 < h ∧ h ≤ (1 - 1 / L) / 64 ∧
      q = 3 * h / (4 * (1 - 1 / L)) ∧ 0 < q ∧ q < 1 ∧ 0 < v ∧
      BoundedVariationOn (collar h) univ ∧ eVariationOn (collar h) univ = 6 ∧
      densityNearBox (twoBox L q) ε ∧ variationGap (twoBox L q) h ∧
      let ψ := gaussianSmooth v (twoBox L q)
      densityNearBox ψ ε ∧ ContDiff ℝ ∞ ψ ∧ StrictAntiOn ψ (Ici 0) ∧ variationGap ψ h := by
  obtain ⟨γ, h, q, s, small⟩ := choose_regime hL hε
  have hh := s.width
  obtain ⟨v, hv, hd, hc, hs, near⟩ :=
    regularize hL s.weight s.lt small (by positivity : 0 < h / 10000)
  have eq := collar_variation hh s.bound
  have bv : BoundedVariationOn (collar h) univ := by
    rw [BoundedVariationOn, eq]
    norm_num
  have gap := s.gap
  subst γ
  refine ⟨h, q, v, hh, s.thin, s.mix, s.weight, s.lt, hv, bv, eq,
    mix_near (by linarith) s.weight s.lt (by linarith), s.robust s.kernel ?_,
    hd, hc, hs, s.robust hd.unit near.le⟩
  simp
  positivity

/-- The unsmoothed counterexamples approach the centered box for each L greater than one. -/
theorem exists_counterexample_close_to_box (L ε : ℝ) (hL : 1 < L) (hε : 0 < ε) :
    ∃ h q : ℝ, 0 < h ∧ h ≤ (1 - 1 / L) / 64 ∧ q = 3 * h / (4 * (1 - 1 / L)) ∧
      0 < q ∧ q < 1 ∧ densityNearBox (twoBox L q) ε ∧
      BoundedVariationOn (collar h) univ ∧ eVariationOn (collar h) univ = 6 ∧
      ENNReal.ofReal (6 + h / 3) <
        eVariationOn (convMaximal volume (twoBox L q) (collar h)) univ := by
  obtain ⟨h, q, _, hh, hb, eq, hq, hq', _, bv, ev, hd, gap, _⟩ :=
    exists_essential_and_smooth_counterexample L ε hL hε
  exact ⟨h, q, hh, hb, eq, hq, hq', hd, bv, ev, gap _ EventuallyEq.rfl⟩

/-- Conjecture 1.1 of Carneiro and Weigt fails for even nonincreasing probability kernels. -/
theorem not_convMaximalVariationConjecture1D :
    ¬ ConvMaximalVariationConjecture1D := by
  intro claim
  obtain ⟨h, q, hh, _, _, _, _, ⟨hn, _, hr, hi, hm, _⟩, bv, eq, gt⟩ :=
    exists_counterexample_close_to_box 2 1 (by norm_num) one_pos
  have le := claim _ hn hr hi hm _ bv
  rw [eq] at le
  have b : ENNReal.ofReal (6 : ℝ) ≤ ENNReal.ofReal (6 + h / 3) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  rw [show ENNReal.ofReal (6 : ℝ) = 6 by norm_num] at b
  exact (not_lt_of_ge (le.trans b)) gt

end PaperLib.MeasureTheory
