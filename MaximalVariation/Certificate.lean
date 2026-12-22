module
public import MaximalVariation.Boxes

/-! # Seven sites for the family at every ratio -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff
namespace PaperLib.MeasureTheory

variable {L γ h q x t : ℝ}

/-- Parameters used throughout the all-radii estimates. -/
structure Regime (L γ h q : ℝ) : Prop where
  large : 1 < L
  gap : γ = 1 - 1 / L
  pos : 0 < γ
  small : γ < 1
  width : 0 < h
  thin : h ≤ γ / 64
  mix : q = 3 * h / (4 * γ)
  weight : 0 < q
  cap : q ≤ 3 / 256

namespace Regime

variable (s : Regime L γ h q)
include s

lemma lt : q < 1 := by linarith [s.cap]

lemma bound : h < 1 := by linarith [s.thin, s.small]

lemma kernel : UnitKernel (twoBox L q) :=
  ⟨mix_nn (by linarith [s.large]) s.weight s.lt, mix_int _ _, mix_mass (by linarith [s.large]) _⟩

lemma balance : q * γ = 3 * h / 4 := by
  have := s.pos
  rw [s.mix]
  field_simp

lemma center : 1 + h / 5 < convMaximal volume (twoBox L q) (collar h) 0 := by
  apply lt_of_lt_of_le _ (s.kernel.lower h 0 one_pos)
  rw [coupled s.width one_pos, mul_one, avg_full le_rfl s.width s.bound,
    avg_full s.large.le s.width s.bound, div_one]
  have e : (1 - q) * (1 + h) + q * ((1 + h) / L) = (1 + h) * (1 - q * γ) := by
    rw [s.gap]
    ring
  rw [e, s.balance]
  nlinarith [s.width, s.thin, s.small]

lemma single (ht : 0 < t) : avg h (γ / 16) t ≤ 1 + 4 * h / 7 := by
  have a := s.width
  have b := s.thin
  have c := s.small
  have d := s.pos
  rcases le_or_gt t (1 - γ / 16 - h) with hr | hr
  · rw [avg_core ht a (by rw [abs_of_pos (by positivity : 0 < γ / 16)]; linarith)]
    linarith
  rcases le_or_gt t (1 + γ / 16 - h) with hb | hb
  · apply (avg_shoulder ht a hb).trans
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  apply (avg_mass ht a s.bound _).trans
  rw [div_le_iff₀ ht]
  nlinarith

lemma outer (ht : 0 < t) (ha : 1 - γ / 16 - h ≤ t) :
    avg h (γ / 16) (L * t) ≤ 1 - 7 * γ / 8 := by
  have a := s.width
  have b := s.thin
  have c := s.small
  have d := s.pos
  have hl : 0 < L := by linarith [s.large]
  apply (avg_mass (mul_pos hl ht) a s.bound _).trans
  rw [div_mul_eq_div_div, div_le_iff₀ ht]
  have e : (1 + h) / L = (1 + h) * (1 - γ) := by rw [s.gap]; ring
  rw [e]
  have g : 0 ≤ (1 - 7 * γ / 8) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left ha g]

lemma valley (hx : |x| = γ / 16) :
    convMaximal volume (twoBox L q) (collar h) x ≤ 1 + h / 100 := by
  apply s.kernel.upper
  intro t ht
  rw [coupled s.width ht, ← avg_abs h x, ← avg_abs h x, hx]
  have a := s.width
  have b := s.weight
  have c := s.cap
  have d := s.pos
  have e := sub_nonneg.mpr s.lt.le
  rcases le_or_gt t (1 - γ / 16 - h) with ha | ha
  · rw [avg_core ht a (by rw [abs_of_pos (by positivity : 0 < γ / 16)]; linarith)]
    have big := s.single (mul_pos (show 0 < L by linarith [s.large]) ht)
    nlinarith [mul_le_mul_of_nonneg_left big b.le]
  have u := mul_le_mul_of_nonneg_left (s.single ht) e
  have v := mul_le_mul_of_nonneg_left (s.outer ht ha.le) b.le
  nlinarith [s.balance]

lemma peak (hx : |x| = 1 - h / 2) :
    2 ≤ convMaximal volume (twoBox L q) (collar h) x := by
  have a := s.width
  have hl : 0 < L := by linarith [s.large]
  let r := h / (4 * L)
  have hr : 0 < r := by unfold r; positivity
  have big : L * r = h / 4 := by unfold r; field_simp
  have lt : r < L * r := by nlinarith [s.large]
  apply le_trans _ (s.kernel.lower h x hr)
  rw [coupled a hr, ← avg_abs h x, ← avg_abs h x, hx,
    avg_peak hr (by linarith) (by linarith) (by linarith [s.bound]),
    avg_peak (mul_pos hl hr) (by linarith) (by linarith) (by linarith [s.bound])]
  linarith

lemma exterior (hx : |x| = 1 + 200 / h) :
    convMaximal volume (twoBox L q) (collar h) x ≤ h / 100 := by
  have a := s.width
  have b (r : ℝ) (hr : 0 < r) : avg h x r ≤ h / 100 := by
    rw [← avg_abs h x, hx]
    rcases le_or_gt r (200 / h) with hs | hs
    · rw [avg_far (by linarith) a]
      positivity
    apply (avg_mass hr a s.bound _).trans
    rw [div_lt_iff₀ a] at hs
    rw [div_le_div_iff₀ hr (by norm_num)]
    nlinarith [s.bound]
  apply s.kernel.upper
  intro r hr
  rw [coupled a hr]
  have hl : 0 < L := by linarith [s.large]
  nlinarith [mul_le_mul_of_nonneg_left (b r hr) (sub_nonneg.mpr s.lt.le),
    mul_le_mul_of_nonneg_left (b (L * r) (mul_pos hl hr)) s.weight.le]

end Regime

lemma choose_regime (hl : 1 < L) {ε : ℝ} (he : 0 < ε) :
    ∃ γ h q : ℝ, Regime L γ h q ∧ 2 * q < ε / 2 := by
  let γ := 1 - 1 / L
  have hg : 0 < γ := by
    unfold γ
    have := one_div_lt_one_div_of_lt one_pos hl
    linarith
  have hg' : γ < 1 := by
    have : 0 < L := by linarith
    exact sub_lt_self _ (by positivity)
  let h := min (γ / 64) (ε * γ / 8)
  have hh : 0 < h := by unfold h; positivity
  have h1 : h ≤ γ / 64 := min_le_left _ _
  have h2 : h ≤ ε * γ / 8 := min_le_right _ _
  let q := 3 * h / (4 * γ)
  refine ⟨γ, h, q, ⟨hl, rfl, hg, hg', hh, h1, rfl, by unfold q; positivity, ?_⟩, ?_⟩
  · unfold q
    rw [div_le_iff₀ (by positivity)]
    linarith
  · unfold q
    field_simp
    nlinarith

end PaperLib.MeasureTheory
