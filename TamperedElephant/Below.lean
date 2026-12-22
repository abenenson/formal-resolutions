module
public import TamperedElephant.Moments
public import TamperedElephant.Schedule

/-! # Drift on doubled blocks and escape at square root scale -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

lemma mean_mono : Monotone (mean nested) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mean_step n (nested_sub n)]
  exact le_add_of_nonneg_right (by unfold bias; positivity)

lemma mean_nonneg (n : ℕ) : 0 ≤ mean nested n := by
  simpa [mean, S] using mean_mono (Nat.zero_le n)

lemma doubled (m : ℕ) (hm : 1 ≤ m) :
    mean nested m + (nested m).card / (4 : ℝ) ≤ mean nested (2 * m) := by
  have h : ∀ k : ℕ, k ≤ m → mean nested m +
      k * ((nested m).card / (4 * (m : ℝ))) ≤ mean nested (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have a : (nested m).card / (4 * (m : ℝ)) ≤ bias nested (m + k) := by
        unfold bias
        apply div_le_div₀ (by positivity) _ (by positivity)
        · push_cast
          linarith [show (k : ℝ) ≤ m by exact_mod_cast (show k ≤ m by omega)]
        · exact_mod_cast card_le_card (nested_mono (Nat.le_add_right m k))
      rw [← Nat.add_assoc, mean_step _ (nested_sub _), Nat.cast_succ, add_mul]
      linarith [ih (by omega)]
  have b := h m le_rfl
  rw [two_mul]
  convert b using 2
  field_simp

lemma early : (1 : ℝ) / 4 ≤ mean nested 8 := by
  have h : 2 ≤ countAt 4 := by
    apply (Nat.le_floor_iff' (by decide : 2 ≠ 0)).mpr
    norm_num
    calc
      (2 : ℝ) = 4 ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have e := nested_size (show 1 ≤ 4 by decide)
  have c : (1 : ℝ) ≤ (nested 4).card := by exact_mod_cast (by omega : 1 ≤ (nested 4).card)
  linarith [doubled 4 (by decide), mean_nonneg 4]

lemma strong_drift {t : ℕ} (ht : 2 ≤ t) : (t : ℝ) ^ 3 / 4 ≤ mean nested (time t) := by
  have h : 8 ≤ t ^ 4 := by
    exact le_trans (by decide : 8 ≤ 2 ^ 4) (Nat.pow_le_pow_left ht 4)
  have a := nested_size (n := t ^ 4) (by omega)
  rw [fourth] at a
  have b : ((nested (t ^ 4)).card : ℝ) + 1 = (t : ℝ) ^ 3 := by exact_mod_cast a
  unfold time
  linarith [doubled (t ^ 4) (by omega), mean_mono h, early]

lemma zero_mean (n : ℕ) : mean (branch false) n = 0 := by
  induction n with
  | zero => simp [mean, S]
  | succ n ih =>
    rw [mean_step _ (branch_sub false n), ih]
    simp [bias, branch]

lemma radius {t : ℕ} (ht : 1 ≤ t) :
    (time t : ℝ) / ((t : ℝ) ^ 3 / 16) ^ 2 = 512 / (t : ℝ) ^ 2 := by
  unfold time
  push_cast
  field_simp
  ring

lemma small_tail : Tendsto (fun t : ℕ ↦ 512 / (t : ℝ) ^ 2) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_pow₀
    (by decide : 2 ≠ 0))

lemma large_radius (R : ℝ) (hR : 0 < R) :
    ∀ᶠ t : ℕ in atTop, R * Real.sqrt (time t) ≤ (t : ℝ) ^ 3 / 16 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (32 * R))]
    with t ht
  have h : Real.sqrt (time t) ≤ 2 * (t : ℝ) ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    unfold time
    push_cast
    nlinarith [show 0 ≤ (t : ℝ) ^ 4 by positivity]
  refine (mul_le_mul_of_nonneg_left h hR.le).trans ?_
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (t : ℝ))]

end TamperedElephant
