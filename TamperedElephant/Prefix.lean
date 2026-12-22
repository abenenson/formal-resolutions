module
public import TamperedElephant.Basic

/-! # A proper sparse prefix and its slowly growing envelope -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

lemma scale_mono {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) : scale n ≤ scale m :=
  Real.sqrt_le_sqrt (add_le_add_right (Real.log_le_log (by positivity)
    (by exact_mod_cast hm)) _)

lemma scale_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale n := by
  simpa [scale] using scale_mono (by decide : 1 ≤ 1) hn

lemma log_four : 1 ≤ Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma scale_four {n : ℕ} (hn : 4 ≤ n) : 4 / 3 ≤ scale n := by
  apply le_trans _ (scale_mono (by decide : 1 ≤ 4) hn)
  unfold scale
  rw [Real.le_sqrt (by norm_num) (by norm_num; linarith [log_four])]
  norm_num
  linarith [log_four]

lemma depth_lt {n : ℕ} (hn : 1 ≤ n) : depth n < n := by
  unfold depth
  split
  · omega
  next h =>
    have a : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    have b := scale_four (n := n) (by omega)
    have c : (n : ℝ) / scale n ≤ ↑(n - 1 : ℕ) := by
      rw [Nat.cast_sub hn, Nat.cast_one, div_le_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt (Nat.ceil_le.mpr c) (by omega)

lemma depth_lower {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ≤ depth n * scale n := by
  have h := scale_four hn
  rw [← div_le_iff₀ (by linarith)]
  unfold depth
  rw [ite_eq_right (by omega)]
  exact Nat.le_ceil _

lemma scale_top : Tendsto scale atTop atTop := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono
    (fun n ↦ le_add_of_nonneg_left zero_le_one) h)

lemma prefix_sparse : Sparse front := by
  have h : Tendsto (fun n : ℕ ↦ 1 / scale n + 1 / (n : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop scale_top (a := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ ↦ by positivity
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [front, card_range, depth, ite_eq_right (by omega)]
  have a := scale_four hn
  have b : 0 < scale n := by linarith
  have c := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / scale n by positivity)
  refine le_trans (div_le_div_of_nonneg_right c.le (by positivity)) ?_
  exact le_of_eq (by field_simp)

lemma envelope_zero :
    Tendsto (fun n : ℕ ↦ 3 * scale n / Real.log n) atTop (nhds 0) := by
  have h : Tendsto (fun n ↦ 6 / scale n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop scale_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
    unfold scale
    positivity
  filter_upwards [eventually_ge_atTop 4] with n hn
  have a := scale_four hn
  have b : 1 ≤ Real.log n := log_four.trans <|
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [div_le_div_iff₀ (by linarith) (by linarith), mul_assoc, ← sq]
  unfold scale
  rw [Real.sq_sqrt (by linarith)]
  linarith

end TamperedElephant
