module
public import TamperedElephant.Past

/-! # Integrating the sampling rule -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

private def nextSign (D : Mask) (n : ℕ) (w : Ω) (r : Row (n + 1)) : ℝ :=
  if r.1.1.val ∈ D (n + 1) then sign r.2 else sign r.1.2 * X D w r.1.1.val

private lemma uniform_avg (n : ℕ) (f : ℕ → ℝ) :
    (∫ i : Fin (n + 1), f i.val ∂uniformOn Set.univ) =
    (∑ i ∈ range (n + 1), f i) / (↑(n + 1 : ℕ) : ℝ) := by
  rw [integral_fintype (.of_finite), ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  simp [measureReal_def, uniformOn_univ, ENNReal.toReal_add, div_eq_mul_inv,
    mul_comm]

private lemma row_avg (D : Mask) (p l : unitInterval) (n : ℕ) (w : Ω) :
    (∫ r, nextSign D n w r ∂row p l (n + 1)) =
      (∑ i ∈ range (n + 1), if i ∈ D (n + 1) then 2 * (l : ℝ) - 1
        else (2 * (p : ℝ) - 1) * X D w i) / (↑(n + 1 : ℕ) : ℝ) := by
  unfold row
  rw [ite_eq_right (Nat.succ_ne_zero _), integral_prod _ (.of_finite),
    integral_prod _ (.of_finite), ← uniform_avg n (fun i ↦
      if i ∈ D (n + 1) then 2 * (l : ℝ) - 1 else (2 * (p : ℝ) - 1) * X D w i)]
  apply integral_congr_ae
  filter_upwards with i
  simp only [integral_bernoulliMeasure, smul_eq_mul, nextSign, sign]
  norm_num
  split_ifs <;> ring

/-- Test (2.4) against any real function of the preceding rows. -/
lemma cross (D : Mask) (p l : unitInterval) {n : ℕ} (hn : 0 < n)
    {f : Ω → ℝ} (hf : Past n f) :
    (∫ w, f w * X D w n ∂law p l) =
    ∫ w, f w * ((∑ i ∈ range n, if i ∈ D n then 2 * (l : ℝ) - 1
      else (2 * (p : ℝ) - 1) * X D w i) / n) ∂law p l := by
  cases n with
  | zero => omega
  | succ n =>
    have h : ∀ r, Past (n + 1) (fun w ↦ nextSign D n w r) := by
      intro r w v h
      have he : X D w r.1.1.val = X D v r.1.1.val := past_X D r.1.1.isLt w v h
      simp only [nextSign, he]
    have e := fresh p l (n + 1) (fun w r ↦ f w * nextSign D n w r)
      (fun r ↦ hf.mul (h r))
    simp_rw [integral_const_mul, row_avg] at e
    simpa only [X.eq_2, nextSign] using e

lemma initial (D : Mask) (p l : unitInterval) : (∫ w, X D w 0 ∂law p l) = 0 := by
  have e := fresh p l 0 (fun _ r ↦ sign r.2) (fun r ↦ Past.const _ _)
  have a : (∫ r, sign r.2 ∂row p l 0) = 0 := by
    unfold row
    rw [integral_prod _ (.of_finite)]
    norm_num [integral_bernoulliMeasure, sign, half]
  simpa only [X.eq_1, a, integral_zero] using e

/-- Mean of increment n + 1, with the convention of division by zero at n = 0. -/
def bias (D : Mask) (n : ℕ) : ℝ := (D n).card / (2 * (n : ℝ))

lemma biased_cross (D : Mask) {n : ℕ} (hn : 0 < n) (hs : D n ⊆ range n)
    {f : Ω → ℝ} (hf : Past n f) :
    (∫ w, f w * X D w n ∂law half high) = (∫ w, f w ∂law half high) * bias D n := by
  rw [cross D half high hn hf, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  congr 1
  norm_num [half, high, ← sum_filter, inter_eq_right.mpr hs, bias]
  ring

end TamperedElephant
