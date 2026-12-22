module
public import TamperedElephant.Correlation

/-! # Control of the critical second moment by the removed prefix -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

/-- Per-step second moment. -/
def v (n : ℕ) : ℝ := M n / n

lemma v_step {n : ℕ} (hn : 1 ≤ n) :
    v (n + 1) = v n + (1 - removed n / n) / (n + 1 : ℝ) := by
  unfold v
  rw [M_step hn, Nat.cast_succ]
  field_simp
  ring

/-- Crude telescoping over [d,n), avoiding a harmonic sum. -/
lemma telescope {d n : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) :
    d * v n ≤ M d + (n : ℝ) - d := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold v
    field_simp
    linarith
  | succ n hn ih =>
    have h := hd.trans hn
    have a : 0 ≤ removed n := (M_nonneg _).trans (removed_lower h)
    have b : (1 - removed n / n) / (n + 1 : ℝ) ≤ 1 / (d : ℝ) := by
      apply div_le_div₀ zero_le_one (sub_le_self _ (div_nonneg a (by positivity)))
        (by positivity)
      exact_mod_cast (by omega : d ≤ n + 1)
    rw [v_step h, Nat.cast_succ, mul_add]
    have c := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg d)
    rw [mul_one_div, div_self (by positivity)] at c
    linarith

lemma v_crude {n : ℕ} (hn : 1 ≤ n) : v n ≤ n := by
  have h : M 1 = 1 := by
    simp [M, second, S, square_X]
  simpa [h] using telescope le_rfl hn

lemma feedback {n : ℕ} (hn : 4 ≤ n) :
    depth n * v n ≤ removed n + n := by
  have a := depth_lower hn
  have hp : 1 ≤ depth n := by
    by_contra! h
    rw [show depth n = 0 by omega, Nat.cast_zero, zero_mul] at a
    exact (not_le_of_gt (by positivity)) a
  linarith [telescope hp (depth_lt (n := n) (by omega)).le,
    removed_lower (n := n) (by omega), Nat.cast_nonneg (α := ℝ) (depth n)]

lemma barrier {n : ℕ} (hn : 4 ≤ n) (ih : v n ≤ 3 * scale n) :
    v (n + 1) ≤ 3 * scale n := by
  have h : 1 ≤ n := by omega
  have hc : (depth n : ℝ) ≤ n := by exact_mod_cast (depth_lt h).le
  have a := mul_le_mul_of_nonneg_right ih
    (show 0 ≤ (n : ℝ) * (n + 1) - depth n by nlinarith [sq_nonneg (n : ℝ)])
  rw [v_step h, ← le_sub_iff_add_le', div_le_iff₀ (by positivity),
    sub_le_comm, le_div_iff₀ (by positivity)]
  linarith [feedback hn, depth_lower hn, Nat.cast_nonneg (α := ℝ) n]

lemma v_bound {n : ℕ} (hn : 1 ≤ n) : v n ≤ 3 * scale n := by
  by_cases h : 4 ≤ n
  · induction n, h using Nat.le_induction with
    | base =>
      have a := v_crude (by decide : 1 ≤ 4)
      norm_num at a
      linarith [scale_four (by decide : 4 ≤ 4)]
    | succ n h ih =>
      have hn' : 1 ≤ n := by omega
      exact (barrier h (ih hn')).trans
        (mul_le_mul_of_nonneg_left (scale_mono hn' (Nat.le_succ n)) (by norm_num))
  have : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
  linarith [v_crude hn, scale_one hn]

lemma energy_eq {n : ℕ} (hn : 2 ≤ n) : energy n = v n / Real.log n := by
  have h : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  unfold energy v M second
  simp_rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * Real.log n), integral_div]
  ring

end TamperedElephant
