module
public import TamperedElephant.Basic

/-! # Permanent labels, exact count and sparse masks -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

lemma mem_nested {n i : ℕ} : i ∈ nested n ↔ i < n ∧ ¬keep i := by
  classical
  simp [nested]

lemma nested_sub (n : ℕ) : nested n ⊆ range n := by
  intro i hi
  exact mem_range.mpr (mem_nested.mp hi).1

lemma nested_mono : Monotone nested := by
  intro m n h i hi
  rw [mem_nested] at *
  exact ⟨hi.1.trans_le h, hi.2⟩

lemma retention (n : ℕ) (h : keep n) : nested (n + 1) = nested n := by
  ext i
  simp only [mem_nested]
  grind

lemma deletion (n : ℕ) (h : ¬keep n) : nested (n + 1) = insert n (nested n) := by
  ext i
  simp only [mem_nested, mem_insert]
  grind

lemma count_mono : Monotone countAt := by
  intro m n h
  exact Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num))

lemma count_step (n : ℕ) : countAt (n + 1) ≤ countAt n + 1 := by
  unfold countAt
  rw [← Nat.floor_add_one (by positivity), Nat.cast_add, Nat.cast_one]
  apply Nat.floor_mono
  simpa using Real.rpow_add_le_add_rpow (a := n) (b := 1) (p := 3 / 4)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)

lemma nested_size {n : ℕ} (hn : 1 ≤ n) : (nested n).card + 1 = countAt n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [retention 0 (.inl rfl)]
    simp [nested, countAt]
  | succ n hn ih =>
    have a : countAt n ≤ countAt (n + 1) := count_mono (Nat.le_succ n)
    have b := count_step n
    by_cases h : keep n
    · rw [retention n h]
      unfold keep at h
      omega
    · have e : n ∉ nested n := by simp [mem_nested]
      rw [deletion n h, card_insert_of_notMem e]
      unfold keep at h
      omega

lemma fourth (t : ℕ) : countAt (t ^ 4) = t ^ 3 := by
  unfold countAt
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    show (↑(4 : ℕ) : ℝ) * (3 / 4) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast,
    ← Nat.cast_pow, Nat.floor_natCast]

lemma nested_sparse : Sparse nested := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n ↦ by positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (Nat.floor_le (by positivity))
  exact_mod_cast (show (nested n).card ≤ countAt n by have := nested_size hn; omega)

lemma branch_sub (b : Bool) (n : ℕ) : branch b n ⊆ range n := by
  cases b
  · simp [branch]
  · exact nested_sub n

end TamperedElephant
