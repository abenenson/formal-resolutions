module
public import MaximalVariation.Certificate
public import MaximalVariation.Variation

/-! # Variation bounds uniform over representatives -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff
namespace PaperLib.MeasureTheory

variable {L γ h q x : ℝ} {F G g : ℝ → ℝ}

/-- Continuity of the reference profile gives positive-measure neighborhoods for sampling. -/
lemma sample_near (hh : 0 < h) (hc : ContinuousAt F x)
    (hd : ∀ y, |G y - F y| ≤ h / 5000) (he : g =ᵐ[volume] G) :
    ∃ y, |y - x| < h / 16 ∧ |g y - F x| ≤ h / 2500 := by
  let U := {y | |y - x| < h / 16 ∧ |F y - F x| < h / 5000}
  have hu : U ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, |y - x| < h / 16 ∧ |F y - F x| < h / 5000
    have t : (0 : ℝ) < h / 5000 := by positivity
    filter_upwards [ball_mem_nhds x (by positivity : 0 < h / 16),
      hc.eventually (ball_mem_nhds (F x) t)] with y a b
    simpa [mem_ball, Real.dist_eq] using And.intro a b
  have pos := Measure.measure_pos_of_mem_nhds volume hu
  have hx : ∃ y ∈ U, g y = G y := by
    by_contra! h
    exact pos.ne' (measure_mono_null (fun y hy ↦ h y hy) (ae_iff.mp he))
  obtain ⟨y, ⟨hy, hz⟩, eq⟩ := hx
  refine ⟨y, hy, ?_⟩
  rw [eq]
  exact (abs_sub_le _ (F y) _).trans (by linarith [hd y])

/-- A common numerical lower bound, uniform over representatives. -/
theorem Regime.transfer (s : Regime L γ h q)
    (hd : ∀ y, |G y - convMaximal volume (twoBox L q) (collar h) y| ≤ h / 5000)
    (he : g =ᵐ[volume] G) :
    ENNReal.ofReal (6 + 67 * h / 200) ≤ eVariationOn g univ := by
  let F := convMaximal volume (twoBox L q) (collar h)
  let y := γ / 16
  let z := 1 - h / 2
  let w := 1 + 200 / h
  have a := s.width
  have b := s.thin
  have c := s.small
  have d := s.pos
  have e : 0 < y := by unfold y; positivity
  have f : 1 - h < z := by unfold z; linarith
  have i : z < 1 := by unfold z; linarith
  have j : 1 < w := by unfold w; exact lt_add_of_pos_right _ (by positivity)
  have k : y < 1 - h := by unfold y; linarith
  have l : 0 < z := by linarith
  have m : 0 < w := by linarith
  have near (x : ℝ) (h1 : |x| ≠ 1 - h) (h2 : |x| ≠ 1) :
      ∃ t, |t - x| < h / 16 ∧ |g t - F x| ≤ h / 2500 :=
    sample_near a (continuous_off_jumps s.large s.weight s.lt a h1 h2) hd he
  have w1 : |-w| = w := by rw [abs_neg, abs_of_pos m]
  have z1 : |-z| = z := by rw [abs_neg, abs_of_pos l]
  have y1 : |-y| = y := by rw [abs_neg, abs_of_pos e]
  have w2 := abs_of_pos m
  have z2 := abs_of_pos l
  have y2 := abs_of_pos e
  obtain ⟨u, hu, eu⟩ := near (-w) (by linarith) (by linarith)
  obtain ⟨v, hv, ev⟩ := near (-z) (by linarith) (by linarith)
  obtain ⟨p, hp, ep⟩ := near (-y) (by linarith) (by linarith)
  obtain ⟨r, hr, er⟩ := near 0 (by rw [abs_zero]; linarith) (by norm_num)
  obtain ⟨t, ht, et⟩ := near y (by linarith) (by linarith)
  obtain ⟨n, hn, en⟩ := near z (by linarith) (by linarith)
  obtain ⟨o, ho, eo⟩ := near w (by linarith) (by linarith)
  rw [abs_lt] at hu hv hp hr ht hn ho
  have sy : 4 * h ≤ y := by unfold y; linarith
  have sz : z = 1 - h / 2 := rfl
  apply le_trans _ (seven g (by linarith : u ≤ v) (by linarith : v ≤ p)
    (by linarith : p ≤ r) (by linarith : r ≤ t) (by linarith : t ≤ n) (by linarith : n ≤ o))
  apply ENNReal.ofReal_le_ofReal
  rw [abs_le] at eu ev ep er et en eo
  unfold F at eu ev ep er et en eo
  linarith only [eu.2, ev.1, ep.2, er.1, et.2, en.1, eo.2, a, s.center,
    s.valley y1, s.valley y2, s.peak z1, s.peak z2, s.exterior w1, s.exterior w2]

lemma Regime.robust (s : Regime L γ h q) {φ : ℝ → ℝ} (k : UnitKernel φ)
    (hd : (∫ x, |φ x - twoBox L q x|) ≤ h / 10000) : variationGap φ h := by
  intro g he
  have e : ∀ y, |convMaximal volume φ (collar h) y -
      convMaximal volume (twoBox L q) (collar h) y| ≤ h / 5000 :=
    fun y ↦ (maximal_change k s.kernel h y).trans (by linarith)
  apply lt_of_lt_of_le _ (s.transfer e he)
  have := s.width
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

end PaperLib.MeasureTheory
