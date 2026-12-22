module
public import TamperedElephant.Moments
public import TamperedElephant.Prefix

/-! # Positive pair correlations for the fixed critical prefix -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

/-- Critical increment as a function of the drivers. -/
abbrev step (i : ℕ) (w : Ω) := X front w i

/-- Uncentered product moment in the critical example. -/
def pair (f g : Ω → ℝ) := ∫ w, f w * g w ∂law high half

lemma pair_comm (f g : Ω → ℝ) : pair f g = pair g f := by simp [pair, mul_comm]

lemma pair_S {n m : ℕ} (hm : m ≤ n) {f : Ω → ℝ} (hf : Past n f) :
    pair f (S front m) = ∑ i ∈ range m, pair f (step i) := by
  unfold pair S step
  simp_rw [mul_sum]
  exact integral_finsetSum _ fun i hi ↦ (hf.mul
    (past_X front ((mem_range.mp hi).trans_le hm))).int _

lemma pair_step {n : ℕ} (hn : 0 < n) {f : Ω → ℝ} (hf : Past n f) :
    pair f (step n) = (pair f (S front n) - pair f (S front (depth n))) / (2 * n) := by
  have hd := (depth_lt hn).le
  have e (w : Ω) :
      (∑ i ∈ range n, if i ∈ front n then 2 * (half : ℝ) - 1
        else (2 * (high : ℝ) - 1) * X front w i) =
      (S front n w - S front (depth n) w) / 2 := by
    unfold S front
    rw [← sum_sdiff_eq_sub (range_mono hd), sum_div]
    have h : range n \ range (depth n) = (range n).filter (· ∉ range (depth n)) := by
      ext
      simp
    rw [h, sum_filter]
    apply sum_congr rfl
    intro i _
    split_ifs <;> norm_num [half, high]
    ring
  unfold pair step
  rw [cross front high half hn hf, ← integral_sub ((hf.mul (past_S front le_rfl)).int _)
    ((hf.mul (past_S front hd)).int _), ← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  rw [e]
  ring

lemma pair_mono {n m : ℕ} {f : Ω → ℝ} (hm : m ≤ n) (hf : Past n f)
    (h : ∀ i, i < n → 0 ≤ pair f (step i)) :
    pair f (S front m) ≤ pair f (S front n) := by
  rw [pair_S hm hf, pair_S le_rfl hf]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i hi _ ↦ h i (mem_range.mp hi)

lemma pair_nonneg (n : ℕ) : ∀ i j, i < n → j < n → 0 ≤ pair (step i) (step j) := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have h (i : ℕ) (hi : i < n) : 0 ≤ pair (step i) (step n) := by
      have hp : Past n (step i) := past_X front hi
      have hn : 0 < n := by omega
      rw [pair_step hn hp]
      exact div_nonneg (sub_nonneg.mpr (pair_mono (depth_lt hn).le hp
        (fun j hj ↦ ih i j hi hj))) (by positivity)
    intro i j hi hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | a
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | b
      · simp [pair, step, ← sq, square_X]
      · rw [pair_comm]; exact h _ b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | b
    · exact h _ a
    exact ih _ _ a b

/-- Cross term removed from the second moment recursion by the fixed prefix. -/
def removed (n : ℕ) := pair (S front n) (S front (depth n))

/-- Critical raw second moment. -/
abbrev M (n : ℕ) := second front high half n

lemma M_nonneg (n : ℕ) : 0 ≤ M n := integral_nonneg (fun _ ↦ sq_nonneg _)

lemma removed_lower {n : ℕ} (hn : 0 < n) : M (depth n) ≤ removed n := by
  have hd := (depth_lt hn).le
  have e : M (depth n) = pair (S front (depth n)) (S front (depth n)) := by
    simp only [M, second, pair, sq]
  rw [e, removed, pair_comm (S front n)]
  apply pair_mono hd (past_S front hd)
  intro i hi
  rw [pair_comm, pair_S hd (past_X front hi)]
  exact sum_nonneg fun j hj ↦ pair_nonneg n _ _ hi ((mem_range.mp hj).trans_le hd)

lemma M_step {n : ℕ} (hn : 0 < n) :
    M (n + 1) = M n + 1 + (M n - removed n) / n := by
  have e := pair_step hn (past_S front le_rfl)
  have a : pair (S front n) (S front n) = M n := by simp only [M, second, pair, sq]
  rw [a] at e
  change pair _ _ = (M n - removed n) / _ at e
  rw [M, second_step]
  change M n + 2 * pair (S front n) (step n) + 1 = _
  rw [e]
  ring

end TamperedElephant
