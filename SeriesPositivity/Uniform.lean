module
public import SeriesPositivity.Mode
public import SeriesPositivity.Polynomial

/-! # The uniform multiplier from gap 240 onward -/

@[expose] public section
namespace SeriesPositivity.Uniform

variable {m n k : ℕ}

/-- First integer at or after 1.12m. -/
def cutoff (m : ℕ) := (28*m + 24)/25

theorem ratio_bounds (m : ℕ) : 0 ≤ ratio m ∧ ratio m ≤ 1/2 := by
  unfold ratio
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem v_nonneg (hm : 120 ≤ m) (n : ℕ) :
    0 ≤ shift (2*m) m (floorV m (1/400) (cutoff m)) n := by
  unfold shift floorV
  split
  · exact mul_nonneg (e_pos (by positivity) _).le
      (mul_nonneg (by norm_num) (e_pos (by positivity) _).le)
  · exact le_rfl

theorem v_large (hm : 120 ≤ m) (hn : 78*m < 25*n) :
    25 * e (3*m) (3*m) ≤ shift (2*m) m (floorV m (1/400) (cutoff m)) n := by
  have h1 : 28*m ≤ 25*cutoff m := by unfold cutoff; omega
  have h2 : 3*cutoff m ≤ 4*m := by unfold cutoff; omega
  have h3 : cutoff m ≤ n-2*m := by unfold cutoff; omega
  rw [shift, ite_eq_left (show 2*m ≤ n by omega), floorV, min_eq_right h3]
  linarith only [large_gain hm h1 h2]

theorem first (hm : 120 ≤ m) (n : ℕ) :
    (1/400) * e (3*m) (min n (cutoff m)) ≤ cube m (ratio m) n +
      shift (2*m) m (fun k ↦ (1-2/3) * floorV m (1/400) (cutoff m) k) n := by
  have hs : shift (2*m) m (fun k ↦ (1-2/3) * floorV m (1/400) (cutoff m) k) n =
      (1/3) * shift (2*m) m (floorV m (1/400) (cutoff m)) n := by
    unfold shift
    split <;> ring
  rw [hs]
  by_cases hn : 25*n ≤ 78*m
  · have h := near_peak (j := min n (cutoff m)) (m := m) (by omega)
      (by unfold cutoff; omega) (min_le_left ..) hn
    linarith only [h, (rising hm hn).1, v_nonneg hm n]
  have h := peak (m := 3*m) (by omega) (min n (cutoff m))
  push_cast at h
  have hb := ratio_bounds m
  have l := global_loss (by omega : 0 < m) hb.1 hb.2 n
  linarith only [h, l.1, v_large hm (lt_of_not_ge hn),
    e_pos (show (0:ℚ) < 3*m by positivity) (3*m)]

theorem start (hm : 120 ≤ m) (hk : 25*k ≤ 28*m) :
    0 ≤ cross m (ratio m) (2*m+k) + e m (2*m) * square m (ratio m) k := by
  have ht := e_pos (show (0:ℚ) < m by positivity) (2*m)
  have hw := (rising hm (show 25*k ≤ 78*m by omega)).2.2 hk
  have hq := mul_le_mul_of_nonneg_left hw ht.le
  have hn : 25*(2*m+k) ≤ 78*m := by omega
  by_cases hl : 59*(2*m)/250 < k
  · have hp := deficit (k := k-59*(2*m)/250) hm hn (by omega)
    have hg := gain (show (0:ℚ) < m by positivity) (show 240 ≤ 2*m by omega) hl (by omega)
    push_cast at hg
    have h₁ : 0 ≤ -(↑(k-59*(2*m)/250) : ℚ)/(2*m) * e (2*m) (2*m+k) +
        e m (2*m) * (1/2 * e (3*m) k) := by
      field_simp
      rw [mul_comm (m:ℚ) 3]
      linarith only [hg]
    linarith only [hp, h₁, hq]
  have hp := deficit (k := 0) hm hn (by omega)
  simp only [Nat.cast_zero, neg_zero, zero_div, zero_mul] at hp
  linarith only [hp, hq, mul_pos ht (e_pos (show (0:ℚ) < 3*m by positivity) k)]

theorem second (hm : 120 ≤ m) (n : ℕ) :
    0 ≤ cross m (ratio m) n + shift (2*m) m
      (fun k ↦ square m (ratio m) k + shift (2*m) m (floorV m (1/400) (cutoff m)) k) n := by
  rw [shift]
  split
  next h =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    have ht := e_pos (show (0:ℚ) < m by positivity) (2*m)
    have hq := mul_le_mul_of_nonneg_left (v_nonneg hm k) ht.le
    by_cases hk : 25*k ≤ 28*m
    · linarith only [start hm hk, hq]
    have hb := ratio_bounds m
    have hp := (global_loss (by omega : 0 < m) hb.1 hb.2 (2*m+k)).2.2
    by_cases hu : 25*k ≤ 78*m
    · have he := near_peak (by omega : 0 < m) (by omega : m ≤ 3*m/2) (by omega) hu
      have hw := (rising hm hu).2.1
      linarith only [hp.1, hq, (middle hm).2, mul_le_mul_of_nonneg_left hw ht.le,
        mul_le_mul_of_nonneg_left he ht.le]
    have hw := (global_loss (by omega : 0 < m) hb.1 hb.2 k).2.1
    have hv := v_large hm (lt_of_not_ge hu)
    have he := e_pos (show (0:ℚ) < 3*m by positivity) (3*m)
    linarith only [hp.1, hp.2, he, mul_le_mul_of_nonneg_left hw ht.le,
      mul_le_mul_of_nonneg_left hv ht.le, mul_le_mul_of_nonneg_right (middle hm).1 he.le]
  next h =>
    have hp := deficit (n := n) (k := 0) hm (by omega) (by omega)
    simpa using hp

/-- Uniform multiplier for all even gaps from 240 onward. -/
theorem large (hm : 120 ≤ m) : Good (2*m) := by
  refine Bounds.good (j := cutoff m) (r := m) (b := ratio m) (q := 2/3) (c := 1/400)
    (even_two_mul m) (by omega) (by positivity) ?_ (by norm_num) ?_ (by norm_num)
    (by norm_num) ?_ (bounds_of_row fun n ↦ ⟨first hm n, second hm n⟩)
  · simp [ratio]
  · exact_mod_cast (show cutoff m ≤ 3*m by unfold cutoff; omega)
  · have hb := ratio_bounds m
    nlinarith [hb.1, hb.2]
