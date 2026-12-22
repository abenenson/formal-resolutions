module
public import SeriesPositivity.Basic

/-! # Direct multipliers at the first four gaps -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

def testAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => testAll p n && p n

def total (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => total f n + f n

namespace Direct

def den (d : ℕ) (r : ℚ) (n : ℕ) : ℚ :=
  if n < d then e (-r) n else if d < n ∧ n % 2 = 0 then e r n else 0

def weight (d : ℕ) (r : ℚ) (n : ℕ) : ℚ :=
  if d ≤ 4 then if d ≤ n ∨ d = 2 then 1 else e r n else e r (min n (d-1))

def check (d : ℕ) (r : ℚ) : Bool :=
  testAll (fun i ↦ decide (weight d r i ≤ 12)) 9 &&
  testAll (fun j ↦ decide (total (fun i ↦ den d r i * weight d r (j+1-i)) (j+2) ≤ 0)) 26 &&
  decide (total (fun i ↦ den d r i * weight d r 8) 18 + 24 * e r 18 ≤ 0)

theorem checks : check 2 2 && check 4 2 && check 6 3 && check 8 4 := by
  decide +kernel

end Direct

theorem testAll_sound {p : ℕ → Bool} {n : ℕ} (h : testAll p n) {i : ℕ} (hi : i < n) :
    p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [testAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.1 hi
    · exact h.2

theorem total_eq (f : ℕ → ℚ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

namespace Direct

theorem sound {d : ℕ} {r : ℚ} (hd : 2 ≤ d) (hu : d ≤ 8) (hr : 0 < r)
    (hr' : r ≤ 4) (hc : check d r) : Good d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have plateau (n : ℕ) (hn : 8 ≤ n) : weight d r n = weight d r 8 := by
    simp [weight, show d ≤ n by omega, hu, min_eq_right (show d-1 ≤ n by omega),
      min_eq_right (show d-1 ≤ 8 by omega)]
  have upper (n : ℕ) : weight d r n ≤ 12 := by
    by_cases hl : n < 9
    · exact of_decide_eq_true (testAll_sound hc.1.1 hl)
    rw [plateau n (by omega)]
    exact of_decide_eq_true (testAll_sound hc.1.1 (by decide : 8 < 9))
  have lower (n : ℕ) : 0 ≤ weight d r n := by
    unfold weight
    split_ifs <;> first | exact (e_pos hr _).le | norm_num
  have h0 : weight d r 0 = 1 := by
    simp [weight, e]
  refine ⟨r, hr, fun f u he hz hle ↦ multiplier (h := PowerSeries.mk (weight d r))
    he hz hle (fun n ↦ by rw [coeff_mk]; exact lower n) (by rw [coeff_mk, h0]) ?_⟩
  intro n
  rw [conv]
  simp only [extremal, coeff_mk, Nat.even_iff]
  change (∑ i ∈ range (n+1), den d r i * weight d r (n-i)) ≤ _
  cases n with
  | zero => simp [den, h0, show 0 < d by omega, e]
  | succ n =>
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    by_cases hs : n < 26
    · rw [← total_eq]
      exact of_decide_eq_true (testAll_sound hc.1.2 hs)
    let a := fun i ↦ den d r i * weight d r (n+1-i)
    have bound (m : ℕ) (hm : 18 ≤ m) :
        (∑ i ∈ range m, a i) + 24 * e r m ≤ 0 := by
      induction m, hm using Nat.le_induction with
      | base =>
        rw [sum_congr (s₂ := range 18) (g := fun i ↦ den d r i * weight d r 8) rfl
          (fun i hi ↦ by
            simp only [mem_range] at hi
            unfold a
            rw [plateau _ (by omega)])]
        rw [← total_eq]
        exact hc.2
      | succ m hm ih =>
        have dec : e r (m+1) ≤ e r m / 2 := by
          rw [e_succ, div_le_iff₀ (by positivity)]
          have hm' : (18 : ℚ) ≤ m := by exact_mod_cast hm
          nlinarith [e_pos hr m]
        have step : a m ≤ e r m * 12 := by
          apply mul_le_mul _ (upper _) (lower _) (e_pos hr _).le
          unfold den
          rw [ite_eq_right (by omega : ¬m < d)]
          split <;> simp [(e_pos hr m).le]
        rw [sum_range_succ]
        linarith
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (e_pos hr _).le))
      (bound (n+2) (by omega))

theorem first (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 4) : Good (2*m) := by
  have h := checks
  simp only [Bool.and_eq_true] at h
  rcases show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega with rfl | rfl | rfl | rfl
  · exact sound (by decide) (by decide) (by norm_num) (by norm_num) h.1.1.1
  · exact sound (by decide) (by decide) (by norm_num) (by norm_num) h.1.1.2
  · exact sound (by decide) (by decide) (by norm_num) (by norm_num) h.1.2
  · exact sound (by decide) (by decide) (by norm_num) (by norm_num) h.2
