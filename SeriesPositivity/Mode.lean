module
public import SeriesPositivity.Coefficients

/-! # Mode bounds for exponential convolutions -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

namespace Uniform

variable {a b r : ℚ} {d k m n : ℕ}

theorem mode_left (ha : 0 < a) (hb : 0 < b) (i j l : ℕ)
    (h : b * (i+l : ℕ) ≤ a * (j+1)) :
    e a i * e b (j+l) ≤ e a (i+l) * e b j := by
  induction l with
  | zero => simp
  | succ l ih =>
    push_cast at h
    have hp := ih (by push_cast; linarith)
    rw [← Nat.add_assoc, ← Nat.add_assoc, e_succ b, e_succ a]
    have hq : b / ((↑(j+l) : ℚ)+1) ≤ a / ((↑(i+l) : ℚ)+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [(Nat.cast_nonneg (α := ℚ) l)]
    convert mul_le_mul hp hq (by positivity) (mul_nonneg (e_pos ha _).le (e_pos hb _).le)
      using 1 <;> ring

theorem mode (ha : 0 < a) (hb : 0 < b) (h : b*m ≤ a*(n+1)) (h' : a*n ≤ b*(m+1)) :
    e (a+b) (m+n) ≤ (m+n+1 : ℚ) * (e a m * e b n) := by
  rw [← coeff_E, ← E_mul, conv]
  apply le_trans (b := ∑ _i ∈ range (m+n+1), e a m * e b n)
  · apply sum_le_sum
    intro i hi
    simp only [mem_range] at hi
    rw [coeff_E, coeff_E]
    by_cases hl : i ≤ m
    · have t := mode_left ha hb i n (m-i) (by rw [Nat.add_sub_of_le hl]; exact h)
      rwa [Nat.add_sub_of_le hl, show n+(m-i) = m+n-i by omega] at t
    · have t := mode_left hb ha (m+n-i) m (i-m)
        (by rw [show m+n-i+(i-m) = n by omega]; exact h')
      rw [show m+n-i+(i-m) = n by omega, show m+(i-m) = i by omega] at t
      simpa only [mul_comm] using t
  · simp [nsmul_eq_mul]

theorem scale (x r : ℚ) (k : ℕ) : e (x*r) k = x^k * e r k := by
  rw [e, e, mul_pow]
  ring

theorem growth {x c : ℚ} (hx : 0 < x) (hc : 0 ≤ c) (m l : ℕ)
    (h : c*((m:ℚ)+l) ≤ x) : c^l * e x m ≤ e x (m+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    push_cast at h
    have hi := ih (by linarith)
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, e_succ, le_div_iff₀ (by positivity)]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hc) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left h (e_pos hx (m+l)).le]

/-- A rational lower bound at the transition. Raising to the 250th power
avoids logarithms and absorbs the rounding of the mode. -/
theorem rate_lower (hd : 240 ≤ d) (hk : 59*d ≤ 250*(k+1)) :
    (3:ℚ)/8 ≤ (309/500:ℚ)^d * (927/118:ℚ)^k := by
  let x := (309/500:ℚ)
  let y := (927/118:ℚ)
  have hx : 0 < x := by norm_num [x]
  have hy : 1 ≤ y := by norm_num [y]
  have hy' : 0 < y := by linarith
  have hz : 1 ≤ x^250*y^59 := by decide +kernel
  have hc : (3:ℚ)^250 ≤ (x^250*y^59)^240 := by decide +kernel
  have hl := hc.trans (pow_le_pow_right₀ hz hd)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hl
  have h : 3 ≤ x^d*y^(k+1) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 250 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d, mul_comm (k+1)]
    exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hk) (by positivity))
  rw [pow_succ, ← mul_assoc] at h
  change _ ≤ x^d*y^k
  linarith only [h, mul_le_mul_of_nonneg_left (show y ≤ 8 by norm_num [y])
    (show 0 ≤ x^d*y^k by positivity)]

theorem base_gain (hr : 0 < r) (hd : 240 ≤ d) (hk : k = 59*d/250) :
    3/10 * e (2*r) (d+k) ≤ d * (e r d * e (3*r) k) := by
  have ha : (250:ℚ)*k ≤ 59*d := by exact_mod_cast (show 250*k ≤ 59*d by omega)
  have hb : (59:ℚ)*d ≤ 250*(k+1) := by exact_mod_cast (show 59*d ≤ 250*(k+1) by omega)
  let a := 500/309*r
  let b := 118/309*r
  have hp : 0 < a := by unfold a; positivity
  have hq : 0 < b := by unfold b; positivity
  have h := mode (m := d) (n := k) hp hq
    (by unfold a b; linarith only [mul_le_mul_of_nonneg_left hb hr.le])
    (by unfold a b; linarith only [mul_le_mul_of_nonneg_left ha hr.le, hr])
  rw [show a+b = 2*r by unfold a b; ring] at h
  have he : e r d = (309/500:ℚ)^d * e a d := by
    rw [← scale, show 309/500*a = r by unfold a; ring]
  have hf : e (3*r) k = (927/118:ℚ)^k * e b k := by
    rw [← scale, show 927/118*b = 3*r by unfold b; ring]
  rw [he, hf]
  have hh := rate_lower (d := d) (k := k) hd (by omega)
  have hd' : (240:ℚ) ≤ d := by exact_mod_cast hd
  have hw : (3:ℚ)/10*(d+k+1) ≤ d*(3/8) := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [← mul_assoc]
  convert mul_le_mul_of_nonneg_right (hw.trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)))
      (mul_nonneg (e_pos hp d).le (e_pos hq k).le) using 1; ring

theorem gain_step {s t : ℚ} (hr : 0 < r) (_hs : 0 ≤ s)
    (h : s * e (2*r) (d+k) ≤ d * (e r d * e (3*r) k))
    (ht : t * (k+1) ≤ s * (3/2) * (d+k+1)) :
    t * e (2*r) (d+(k+1)) ≤ d * (e r d * e (3*r) (k+1)) := by
  rw [← Nat.add_assoc, e_succ, e_succ (3*r)]
  push_cast
  field_simp
  rw [mul_comm r 3]
  linarith only [mul_le_mul_of_nonneg_right ht (e_pos (show 0 < 2*r by positivity) (d+k)).le,
    mul_le_mul_of_nonneg_right h (show (0:ℚ) ≤ d+k+1 by positivity)]

theorem gain (hr : 0 < r) (hd : 240 ≤ d) (hk : 59*d/250 < k) (hu : 25*k ≤ 14*d) :
    (2:ℚ)*(↑(k-59*d/250) : ℚ) * e (2*r) (d+k) ≤ d * (e r d * e (3*r) k) := by
  let i := 59*d/250
  have first : (2:ℚ) * e (2*r) (d+(i+1)) ≤ d * (e r d * e (3*r) (i+1)) := by
    apply gain_step hr (by norm_num) (base_gain hr hd (show i = _ from rfl))
    have hi : (250:ℚ)*i ≤ 59*d := by exact_mod_cast (show 250*i ≤ 59*d by unfold i; omega)
    have hd' : (240:ℚ) ≤ d := by exact_mod_cast hd
    linarith
  change i + 1 ≤ k at hk
  change (2:ℚ)*(↑(k-i) : ℚ) * _ ≤ _
  induction k, hk using Nat.le_induction with
  | base => simpa using first
  | succ k hk ih =>
    apply gain_step hr (by positivity) (ih (by omega))
    have h1 : (1:ℚ) ≤ ↑(k-i) := by exact_mod_cast (show 1 ≤ k-i by omega)
    rw [Nat.succ_sub (show i ≤ k by omega)]
    push_cast
    have h2 : (25:ℚ)*(k+1) ≤ 14*d := by exact_mod_cast hu
    have h3 : (2:ℚ)*(k+1) ≤ 3/2*(d+k+1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (show (0:ℚ) ≤ ↑(k-i) by positivity),
      mul_le_mul_of_nonneg_right h1 (show (0:ℚ) ≤ k+1 by positivity)]

/-- The cost of replacing a sum by its largest term is linear. -/
theorem power_linear {x C : ℚ} (hx : 101/100 ≤ x) (hc : 0 ≤ C)
    (base : C * (3*120+1) ≤ x^120) (hm : 120 ≤ m) :
    C * (3*(m:ℚ)+1) ≤ x^m := by
  induction m, hm using Nat.le_induction with
  | base => exact_mod_cast base
  | succ m hm ih =>
    rw [pow_succ]
    push_cast
    have hm' : (120:ℚ) ≤ m := by exact_mod_cast hm
    linarith only [mul_le_mul ih hx (by norm_num) (by positivity),
      mul_le_mul_of_nonneg_left hm' hc, hc]

theorem three_power (hm : 120 ≤ m) (hk : 3*m ≤ 25*k) :
    10000 * (3*(m:ℚ)+1) ≤ (3:ℚ)^k := by
  have h : 10000 * (3*(m:ℚ)+1) ≤ (1136/1000:ℚ)^m :=
    power_linear (by norm_num) (by norm_num) (by decide +kernel) hm
  apply h.trans
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 25 ≠ 0)).mp
  rw [← pow_mul, mul_comm m, pow_mul, ← pow_mul (3:ℚ), mul_comm k]
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) hk)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by decide +kernel) _

theorem peak (hm : 0 < m) (k : ℕ) : e m k ≤ e m m := by
  rcases le_total k m with h | h
  · exact e_mono h le_rfl
  · exact e_anti (by positivity) (by linarith) h

theorem near_peak {j : ℕ} (hm : 0 < m) (hj : j ≤ 3*m/2) (hk : j ≤ k)
    (hu : 25*k ≤ 78*m) : e (3*m) j ≤ e (3*m) k := by
  have hr : 0 < 3*(m:ℚ) := by positivity
  rcases le_total k (3*m) with h | h
  · exact e_mono hk (by exact_mod_cast h)
  let i := k-3*m
  have hi : j+2*i ≤ 2*m := by unfold i; omega
  have h1 := growth hr (show (0:ℚ) ≤ 3/2 by norm_num) j (2*i) (by
    have : (j:ℚ)+2*i ≤ 2*m := by exact_mod_cast hi
    push_cast
    linarith)
  have h2 := e_mono (a := 3*(m:ℚ)) (n := 3*m) (l := j+2*i) (by omega) (by simp)
  have h3 := growth hr (show (0:ℚ) ≤ 1/2 by norm_num) (3*m) i (by
    have : (3:ℚ)*m+i ≤ 4*m := by exact_mod_cast (show 3*m+i ≤ 4*m by unfold i; omega)
    push_cast
    linarith)
  rw [show 3*m+i = k by unfold i; omega] at h3
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h1.trans h2)
    (show (0:ℚ) ≤ (1/2:ℚ)^i by positivity)).trans h3)
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact le_mul_of_one_le_left (e_pos hr _).le (one_le_pow₀ (by norm_num))

theorem central (hm : 0 < m) :
    e (3*m) (3*m) ≤ (3*(m:ℚ)+1) * (e m (2*m) * e (4*m) m) := by
  have h := mode (m := 2*m) (n := m) (show 0 < 2*(m:ℚ) by positivity)
    (show 0 < (m:ℚ) by positivity) (by push_cast; nlinarith) (by push_cast; nlinarith)
  rw [show 2*(m:ℚ)+m = 3*m by ring, show 2*m+m = 3*m by omega] at h
  push_cast at h
  rw [show 2*(m:ℚ)+m+1 = 3*m+1 by ring, scale 2] at h
  rw [scale 4, show (4:ℚ) = 2^2 by norm_num, ← pow_mul]
  convert h using 1
  ring

theorem large_gain (hm : 120 ≤ m) (hk : 28*m ≤ 25*k) (hk' : 3*k ≤ 4*m) :
    10000 * e (3*m) (3*m) ≤ e m (2*m) * e (4*m) k := by
  have h := central (m := m) (by omega)
  have h1 := three_power hm (k := k-m) (by omega)
  have h2 := growth (show 0 < 4*(m:ℚ) by positivity) (show (0:ℚ) ≤ 3 by norm_num) m (k-m)
    (by
      rw [Nat.cast_sub (by omega)]
      have : (3:ℚ)*k ≤ 4*m := by exact_mod_cast (show 3*k ≤ 4*m by omega)
      linarith)
  rw [Nat.add_sub_of_le (by omega)] at h2
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [← mul_assoc]
  have ht := e_pos (show (0:ℚ) < m by positivity) (2*m)
  have hv := e_pos (show 0 < 4*(m:ℚ) by positivity) m
  linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg ht.le hv.le),
    mul_le_mul_of_nonneg_left h2 ht.le]

theorem middle (hm : 120 ≤ m) :
    1 ≤ e m (2*m) ∧ 200 * e (2*m) (2*m) ≤ e m (2*m) * e (3*m) m := by
  have hr : 0 < (m:ℚ) := by positivity
  have h3 : 0 < 3*(m:ℚ) := by positivity
  have ht := e_pos hr (2*m)
  have h₀ := central (m := m) (by omega)
  have h₁ : e (3*m) (2*m) ≤ e (3*m) (3*m) :=
    e_mono (by omega) (by simp)
  have h₂ := growth h3 (show (0:ℚ) ≤ 3/2 by norm_num) m m (by linarith)
  rw [← two_mul] at h₂
  have h₃ := power_linear (x := 9/8) (C := 200) (by norm_num) (by norm_num)
    (by decide +kernel) hm
  have eq : e (4*m) m = (4/3:ℚ)^m * e (3*m) m := by rw [← scale]; congr 1; ring
  rw [eq] at h₀
  have hl : 200 * (3*(m:ℚ)+1) * (4/3:ℚ)^m ≤ (3/2:ℚ)^m := by
    apply le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
    rw [← mul_pow]
    norm_num
  have hu : 0 < 3*(m:ℚ)+1 := by positivity
  have hv := e_pos h3 m
  constructor
  · have hw := mul_le_mul_of_nonneg_right hl hv.le
    apply le_of_mul_le_mul_right _ (mul_pos hu (mul_pos
      (show (0:ℚ) < (4/3:ℚ)^m by positivity) hv))
    linarith only [hw, h₂, h₁, h₀, mul_pos hu (mul_pos
      (show (0:ℚ) < (4/3:ℚ)^m by positivity) hv)]
  · have he : (3/2:ℚ)^m * e (2*m) (2*m) ≤ e (3*m) (2*m) := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) (by omega : m ≤ 2*m))
        (e_pos (show 0 < 2*(m:ℚ) by positivity) (2*m)).le)
      rw [← scale, show (3/2:ℚ)*(2*m) = 3*m by ring]
    apply le_of_mul_le_mul_left _ (mul_pos hu (show (0:ℚ) < (4/3:ℚ)^m by positivity))
    linarith only [he, h₁, h₀, mul_le_mul_of_nonneg_right hl
      (e_pos (show 0 < 2*(m:ℚ) by positivity) (2*m)).le]

theorem global_loss (hm : 0 < m) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (n : ℕ) :
    -7 * e (3*m) (3*m) ≤ cube m b n ∧ -3 * e (3*m) (3*m) ≤ square m b n ∧
    -2 * e (2*m) (2*m) ≤ cross m b n ∧ e (2*m) (2*m) ≤ e (3*m) (3*m) := by
  have he (j : ℕ) (hj : 0 < j) (k : ℕ) (hk : 1 ≤ k) :
      entry j b n k ≤ (1/2)*e j j := by
    unfold entry
    split
    · exact mul_le_mul ((pow_le_pow_of_le_one hb (by linarith) hk).trans
        (by simpa using hb')) (peak hj _) (e_pos (by positivity) _).le (by norm_num)
    · exact mul_nonneg (by norm_num) (e_pos (by positivity) _).le
  have ha := he (3*m) (by omega)
  have hp := he (2*m) (by omega)
  push_cast at ha hp
  have h3 : 0 < 3*(m:ℚ) := by positivity
  have h2 : 0 < 2*(m:ℚ) := by positivity
  have hn := entry_nn h3 hb n
  have hq := entry_nn h2 hb n
  unfold cube square cross
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [ha 1 le_rfl, ha 5 (by decide), ha 6 (by decide), hn 3, e_pos h3 n,
      e_pos h3 (3*m)]
  · linarith only [ha 1 le_rfl, ha 2 (by decide), hn 3, hn 4, e_pos h3 n, e_pos h3 (3*m)]
  · linarith only [hp 1 le_rfl, hp 2 (by decide), hq 3, hq 4, e_pos h2 n, e_pos h2 (2*m)]
  · apply le_trans _ (e_mono (l := 2*m) (by omega) (by simp))
    unfold e
    gcongr
    norm_num
