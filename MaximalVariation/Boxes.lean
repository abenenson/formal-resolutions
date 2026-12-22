module
public import MaximalVariation.Operator

/-! # Interval overlap and the coupled averages -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff
namespace PaperLib.MeasureTheory

variable {h x y t r R L q : ℝ}

/-- Length cut from the symmetric interval of radius b. -/
def overlap (b x t : ℝ) := max (min (x + t) b - max (x - t) (-b)) 0

/-- A single centered average, evaluated by subtracting the inner plateau once. -/
def avg (h x t : ℝ) := (2 * overlap 1 x t - overlap (1 - h) x t) / (2 * t)

private def window (a b : ℝ) := (Icc a b).indicator (fun _ ↦ (1 : ℝ))

private lemma window_int (a b : ℝ) : Integrable (window a b) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

private lemma window_prod (x t b : ℝ) :
    (fun y ↦ window (x - t) (x + t) y * window (-b) b y) =
      window (max (x - t) (-b)) (min (x + t) b) := by
  ext y
  unfold window
  rw [← show Icc (x - t) (x + t) ∩ Icc (-b) b =
    Icc (max (x - t) (-b)) (min (x + t) b) from Icc_inter_Icc]
  by_cases h : y ∈ Icc (x - t) (x + t) <;> simp [indicator, h]

private lemma box_weight (hr : 0 < r) (x y R : ℝ) :
    weight (uniformBox R) x r y =
      (2 * (R * r))⁻¹ * window (x - R * r) (x + R * r) y := by
  have h : |r⁻¹ * (x - y)| ≤ R ↔ y ∈ Icc (x - R * r) (x + R * r) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀' hr, abs_le, mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simp only [weight, uniformBox, h, window, indicator]
  split <;> simp [mul_assoc, mul_left_comm, mul_comm]

private lemma collar_windows (hh : 0 < h) (y : ℝ) :
    collar h y = 2 * window (-1) 1 y - window (-(1 - h)) (1 - h) y := by
  simp only [window, indicator, mem_Icc, collar, abs_le]
  split_ifs <;> norm_num
  grind

lemma box_response (hh : 0 < h) (hr : 0 < r) (x R : ℝ) :
    response (uniformBox R) h x r = avg h x (R * r) := by
  let t := R * r
  let W := fun b ↦ window (max (x - t) (-b)) (min (x + t) b)
  have hw (b : ℝ) : ∫ y, W b y = overlap b x t := by
    unfold W window
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
      mul_one]
    rfl
  have idw (y : ℝ) :
      weight (uniformBox R) x r y * collar h y =
        (2 * t)⁻¹ * (2 * W 1 y - W (1 - h) y) := by
    rw [box_weight hr, collar_windows hh]
    unfold W
    rw [← window_prod, ← window_prod]
    unfold t
    ring
  unfold response
  simp_rw [idw]
  have iw (b : ℝ) : Integrable (W b) := window_int _ _
  rw [integral_const_mul, integral_sub ((iw 1).const_mul 2) (iw (1 - h)),
    integral_const_mul, hw, hw]
  unfold avg t
  ring

lemma coupled (hh : 0 < h) (hr : 0 < r) (x L q : ℝ) :
    response (twoBox L q) h x r = (1 - q) * avg h x r + q * avg h x (L * r) := by
  have eq (y : ℝ) :
      weight (twoBox L q) x r y * collar h y =
        (1 - q) * (weight (uniformBox 1) x r y * collar h y) +
          q * (weight (uniformBox L) x r y * collar h y) := by
    unfold weight twoBox
    ring
  unfold response
  simp_rw [eq]
  rw [integral_add ((response_int (box_int 1) h x hr).const_mul _)
    ((response_int (box_int L) h x hr).const_mul _), integral_const_mul, integral_const_mul]
  change (1 - q) * response (uniformBox 1) h x r + q * response (uniformBox L) h x r = _
  rw [box_response hh hr, box_response hh hr, one_mul]

lemma overlap_neg (b x t : ℝ) : overlap b (-x) t = overlap b x t := by
  unfold overlap
  congr 1
  grind

lemma avg_neg (h x t : ℝ) : avg h (-x) t = avg h x t := by
  simp [avg, overlap_neg]

lemma avg_core (ht : 0 < t) (hh : 0 < h) (hc : |x| + t ≤ 1 - h) : avg h x t = 1 := by
  have e (b : ℝ) (hb : 1 - h ≤ b) : overlap b x t = 2 * t := by
    have := abs_le.mp (show |x| ≤ 1 - h - t by linarith)
    unfold overlap
    rw [min_eq_left (by linarith), max_eq_left (show -b ≤ x - t by linarith),
      max_eq_left (by linarith)]
    ring
  rw [avg, e _ (by linarith), e _ le_rfl]
  field_simp
  ring

lemma avg_peak (ht : 0 < t) (ha : 1 - h ≤ x - t) (hb : x + t ≤ 1) (hx : 0 ≤ x) :
    avg h x t = 2 := by
  have a : overlap 1 x t = 2 * t := by
    unfold overlap
    rw [min_eq_left hb, max_eq_left (show -1 ≤ x - t by linarith), max_eq_left (by linarith)]
    ring
  have b : overlap (1 - h) x t = 0 := by
    unfold overlap
    grind
  rw [avg, a, b]
  field_simp
  ring

lemma avg_far (ha : 1 ≤ x - t) (hh : 0 < h) : avg h x t = 0 := by
  have e (b : ℝ) (hb : b ≤ 1) : overlap b x t = 0 := by
    unfold overlap
    grind
  rw [avg, e _ le_rfl, e _ (by linarith)]
  ring

lemma avg_full (ht : 1 ≤ t) (hh : 0 < h) (hh' : h < 1) :
    avg h 0 t = (1 + h) / t := by
  have e (b : ℝ) (h0 : 0 ≤ b) (hb : b ≤ 1) : overlap b 0 t = 2 * b := by
    unfold overlap
    rw [min_eq_right (by linarith), max_eq_right (show 0 - t ≤ -b by linarith),
      max_eq_left (by linarith)]
    ring
  rw [avg, e _ zero_le_one le_rfl, e _ (by linarith) (by linarith)]
  ring

lemma avg_mass (ht : 0 < t) (hh : 0 < h) (hh' : h < 1) (x : ℝ) :
    avg h x t ≤ (1 + h) / t := by
  suffices 2 * overlap 1 x t - overlap (1 - h) x t ≤ 2 * (1 + h) by
    rw [avg]
    field_simp
    linarith
  have a : overlap 1 x t ≤ 2 := by unfold overlap; grind
  have b : overlap 1 x t - overlap (1 - h) x t ≤ 2 * h := by
    unfold overlap
    grind
  linarith

lemma avg_shoulder (ht : 0 < t) (hh : 0 < h) (ha : t ≤ 1 + x - h) :
    avg h x t ≤ 1 + h / (2 * t) := by
  have a : overlap 1 x t ≤ 2 * t := by unfold overlap; grind
  have b : overlap 1 x t - overlap (1 - h) x t ≤ h := by
    unfold overlap
    grind
  rw [avg]
  field_simp
  linarith

lemma overlap_diff (b x y t : ℝ) : |overlap b x t - overlap b y t| ≤ 2 * |x - y| := by
  unfold overlap
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le ?_ (by simp)
  have hm := abs_min_sub_min_le_max (x + t) b (y + t) b
  have hn := abs_max_sub_max_le_max (x - t) (-b) (y - t) (-b)
  simp only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, sub_self, abs_zero,
    max_eq_left (abs_nonneg (x - y))] at hm hn
  rw [abs_le] at hm hn ⊢
  constructor <;> linarith

lemma avg_diff (ht : 0 < t) (x y h : ℝ) :
    |avg h x t - avg h y t| ≤ 3 * |x - y| / t := by
  rw [avg, avg, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
  have a := abs_le.mp (overlap_diff 1 x y t)
  have b := abs_le.mp (overlap_diff (1 - h) x y t)
  field_simp
  rw [abs_le]
  constructor <;> linarith

lemma avg_abs (h x t : ℝ) : avg h |x| t = avg h x t := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, avg_neg]

private lemma small_equal (hh : 0 < h) (ht : 0 < t) {d : ℝ} (hd : t < d)
    (hy : |x - y| < d)
    (hx : |x| + 2*d ≤ 1 - h ∨
      (1 - h + 2*d ≤ |x| ∧ |x| + 2*d ≤ 1) ∨ 1 + 2*d ≤ |x|) :
    avg h x t = avg h y t := by
  have a := abs_le.mp ((abs_abs_sub_abs_le_abs_sub x y).trans hy.le)
  rcases hx with h1 | ⟨h1,h2⟩ | h1
  · rw [avg_core ht hh (by linarith : |x| + t ≤ 1 - h),
      avg_core ht hh (by linarith : |y| + t ≤ 1 - h)]
  · rw [← avg_abs h x, ← avg_abs h y, avg_peak ht (by linarith) (by linarith) (abs_nonneg x),
      avg_peak ht (by linarith) (by linarith) (abs_nonneg y)]
  · rw [← avg_abs h x, ← avg_abs h y, avg_far (by linarith : 1 ≤ |x| - t) hh,
      avg_far (by linarith : 1 ≤ |y| - t) hh]

/-- Small radii are locally constant. All other radii share one Lipschitz bound. -/
theorem continuous_off_jumps (hl : 1 < L) (hq : 0 < q) (hq' : q < 1) (hh : 0 < h)
    (hx : |x| ≠ 1 - h) (hx' : |x| ≠ 1) :
    ContinuousAt (convMaximal volume (twoBox L q) (collar h)) x := by
  have k : UnitKernel (twoBox L q) :=
    ⟨mix_nn (by linarith) hq hq', mix_int _ _, mix_mass (by linarith) _⟩
  let d := min (|(|x| - (1 - h))| / 2) (|(|x| - 1)| / 2)
  have hd : 0 < d := lt_min (half_pos (abs_pos.mpr (sub_ne_zero.mpr hx)))
    (half_pos (abs_pos.mpr (sub_ne_zero.mpr hx')))
  have sep : |x| + 2*d ≤ 1 - h ∨
      (1 - h + 2*d ≤ |x| ∧ |x| + 2*d ≤ 1) ∨ 1 + 2*d ≤ |x| := by
    have a : d ≤ |(|x| - (1 - h))| / 2 := min_le_left _ _
    have b : d ≤ |(|x| - 1)| / 2 := min_le_right _ _
    rcases le_total |x| (1 - h) with h1 | h1
    · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at a
      exact Or.inl (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)] at a
    rcases le_total |x| 1 with h2 | h2
    · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at b
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr h2)] at b
    exact Or.inr (Or.inr (by linarith))
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨min d (ε * d / 6), by positivity, ?_⟩
  intro y hy
  rw [dist_comm, Real.dist_eq, lt_min_iff] at hy
  have uniform (t : ℝ) (ht : 0 < t) : |avg h x t - avg h y t| ≤ ε / 2 := by
    rcases lt_or_ge t d with hs | hs
    · rw [small_equal hh ht hs hy.1 sep, sub_self, abs_zero]
      positivity
    · apply (avg_diff ht x y h).trans
      rw [div_le_iff₀ ht]
      nlinarith [hy.2]
  have bound (r : ℝ) (hr : 0 < r) :
      |response (twoBox L q) h x r - response (twoBox L q) h y r| ≤ ε / 2 := by
    rw [coupled hh hr, coupled hh hr]
    have a := abs_le.mp (uniform r hr)
    have b := abs_le.mp (uniform (L * r) (mul_pos (by linarith) hr))
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr hq'.le),
        mul_le_mul_of_nonneg_left b.1 hq.le]
    · nlinarith [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr hq'.le),
        mul_le_mul_of_nonneg_left b.2 hq.le]
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [abs_sub_le_iff]
  constructor <;> apply sub_le_iff_le_add.mpr <;> apply k.upper <;> intro r hr
  · linarith [(abs_le.mp (bound r hr)).1, k.lower h x hr]
  · linarith [(abs_le.mp (bound r hr)).2, k.lower h y hr]

end PaperLib.MeasureTheory
