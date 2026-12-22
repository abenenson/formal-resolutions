module
public import SeriesPositivity.Coefficients

/-! # Lower bounds in the rising and transition regions -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

namespace Uniform

def falling (z h : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (z - k*h) * falling z h k

def ca (z h : ℚ) :=
  1 - 3*z + 5*falling z h 3 - 3*falling z h 5 - falling z h 6
def cw (z h : ℚ) :=
  1 - 2*z - falling z h 2 + 2*falling z h 3 + falling z h 4
def cp (z h : ℚ) :=
  1 - z - 2*falling z h 2 + falling z h 3 + falling z h 4

theorem falling_eq (n k : ℕ) (h : ℚ) :
    falling (n*h) h k = n.descFactorial k * h^k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_sub hkn]
      ring
    · simp [Nat.descFactorial_of_lt (lt_of_not_ge hkn)]

theorem entry_eq {x h : ℚ} (_hx : 0 < x) (n k : ℕ) :
    entry x (x*h) n k = e x n * falling (n*h) h k := by
  rw [falling_eq, entry]
  split
  next hk =>
    have he : (↑(n-k).factorial : ℚ) * n.descFactorial k = n.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    unfold e
    rw [mul_pow]
    field_simp
    rw [show x^n = x^(n-k)*x^k by rw [← pow_add, Nat.sub_add_cancel hk], ← he]
    ring
  next hk => simp [Nat.descFactorial_of_lt (lt_of_not_ge hk)]

theorem normalization {x h : ℚ} (hx : 0 < x) (n : ℕ) :
    (cube x (3*x*h) n = e (3*x) n * ca (n*h) h) ∧
    (square x (3*x*h) n = e (3*x) n * cw (n*h) h) ∧
    (cross x (2*x*h) n = e (2*x) n * cp (n*h) h) := by
  have f : falling (n*h) h 1 = n*h := by simp [falling]
  simp only [cube, square, cross, ca, cw, cp, entry_eq (show 0 < 3*x by positivity),
    entry_eq (show 0 < 2*x by positivity), f]
  constructor
  · ring
  constructor <;> ring

theorem falling_le (n k : ℕ) {h : ℚ} (hh : 0 ≤ h) :
    falling (n*h) h k ≤ (n*h)^k := by
  rw [falling_eq, mul_pow]
  gcongr
  exact_mod_cast Nat.descFactorial_le_pow n k

theorem fall3 (z h : ℚ) (hz : 0 ≤ z) :
    z^3 - 3*h*z^2 ≤ falling z h 3 := by
  norm_num [falling]
  linarith [mul_nonneg hz (sq_nonneg h)]

theorem fall4 (z h : ℚ) (hz : 0 ≤ z) (hl : h ≤ z) :
    z^4 - 6*h*z^3 ≤ falling z h 4 := by
  norm_num [falling]
  linarith [mul_nonneg (mul_nonneg (sq_nonneg h) hz)
    (show 0 ≤ 11*z - 6*h by linarith)]

theorem early (n : ℕ) {h : ℚ} (hh : 0 ≤ h) (hu : h ≤ 1/720)
    (hz : n*h ≤ 52/100) :
    1/400 ≤ ca (n*h) h ∧ 1/100 ≤ cw (n*h) h ∧ (n*h ≤ 19/100 → 1/2 ≤ cw (n*h) h) := by
  let z := n*h
  change z ≤ _ at hz
  have hp : 0 ≤ z := by unfold z; positivity
  have hm : 2096/10000 ≤ 1-z-z^2 := by nlinarith
  have h3 := fall3 z h hp
  have h4 : z^4 - 6*h*z^3 ≤ falling z h 4 := by
    by_cases hn : n = 0
    · simp [z, hn, falling]
    exact fall4 z h hp (by simpa [z] using
      (mul_le_mul_of_nonneg_right (show (1:ℚ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) hh))
  have hc : (1-z-z^2)^3 - 15*h*z^2 ≤ ca z h := by
    have f5 : falling z h 5 ≤ z^5 := falling_le n 5 hh
    have f6 : falling z h 6 ≤ z^6 := falling_le n 6 hh
    unfold ca
    linarith
  have hw : (1-z-z^2)^2 - 6*h*z^2 - 6*h*z^3 ≤ cw z h := by
    have f2 : falling z h 2 ≤ z^2 := falling_le n 2 hh
    unfold cw
    linarith
  have m2 : h*z^2 ≤ (1/720)*(52/100 : ℚ)^2 := by gcongr
  have m3 : h*z^3 ≤ (1/720)*(52/100 : ℚ)^3 := by gcongr
  refine ⟨le_trans ?_ hc, le_trans ?_ hw, fun ht ↦ le_trans ?_ hw⟩
  · linarith only [pow_le_pow_left₀ (by norm_num) hm 3, m2]
  · linarith only [pow_le_pow_left₀ (by norm_num) hm 2, m2, m3]
  · change z ≤ _ at ht
    have he : 77/100 ≤ 1-z-z^2 := by nlinarith
    linarith only [pow_le_pow_left₀ (by norm_num) he 2, m2, m3]

/-- The deficit in the transition is at most one unit per excess index,
in units of the normalized coefficient divided by d. -/
theorem transition (n d k : ℕ) (hd : 240 ≤ d)
    (hn : 25*n ≤ 39*d) (hk : 250*n ≤ 309*d + 250*k) :
    -(k : ℚ) / d ≤ cp (n * (1 / (2*((d:ℚ)+1)))) (1 / (2*((d:ℚ)+1))) := by
  let h : ℚ := 1 / (2*(d+1 : ℚ))
  let z := n*h
  have hd' : (240:ℚ) ≤ d := by exact_mod_cast hd
  have hh : 0 < h := by unfold h; positivity
  have hp : 0 ≤ z := by unfold z; positivity
  have hu : h ≤ 1/480 := by unfold h; gcongr; linarith
  have hz : z ≤ 78/100 := by
    have h' : (25:ℚ)*n ≤ 39*d := by exact_mod_cast hn
    unfold z h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have ht : z ≤ 618/1000 - 1236/1000*h + k*h := by
    have h' : (250:ℚ)*n ≤ 309*d + 250*k := by exact_mod_cast hk
    unfold z h
    field_simp
    linarith
  have h4 : z^4 - 6*h*z^3 ≤ falling z h 4 := by
    by_cases h0 : n = 0
    · simp [z, h0, falling]
    exact fall4 z h hp (by simpa [z] using
      (mul_le_mul_of_nonneg_right (show (1:ℚ) ≤ n by
        exact_mod_cast (show 1 ≤ n by omega)) hh.le))
  have he : falling z h 2 = z^2-h*z := by norm_num [falling]; ring
  have lower : (1-z^2)*(1-z-z^2) + h*(2*z-3*z^2-6*z^3) ≤ cp z h := by
    unfold cp
    linarith only [he, h4, fall3 z h hp]
  have hw : -(k:ℚ)/d ≤ -2*k*h := by
    unfold h
    field_simp
    linarith [(Nat.cast_nonneg (α := ℚ) k)]
  apply hw.trans
  apply le_trans _ lower
  have hk' : 0 ≤ k*h := by positivity
  by_cases hs : z ≤ 618/1000
  · have h1 : 13/10*(618/1000-z) ≤ (1-z^2)*(1-z-z^2) := by
      have h2 : 13/10 ≤ (1-z^2)*(1+618/1000+z) := by
        nlinarith [show z^3 ≤ (618/1000 : ℚ)^2*z from
          by rw [pow_succ]; gcongr]
      nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hs)]
    have h2 : -(14/10) ≤ 2*z-3*z^2-6*z^3 := by
      nlinarith [pow_le_pow_left₀ hp hs 3]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hh.le, hh, ht, hk']
  · have h1 : -(3/2)*(z-618/1000) ≤ (1-z^2)*(1-z-z^2) := by
      have h2 : (1-z^2)*(1+618/1000+z) ≤ 3/2 := by
        apply le_trans (b := (1-(618/1000 : ℚ)^2)*(1+618/1000+78/100))
        · gcongr; linarith
        · norm_num
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ z-618/1000)]
    have h2 : -(14/10)-15*(z-618/1000) ≤ 2*z-3*z^2-6*z^3 := by
      nlinarith [show z^3 ≤ (78/100 : ℚ)^3 from by gcongr,
        mul_nonneg (show 0 ≤ z-618/1000 by linarith)
          (show 0 ≤ (78/100)^2-z^2 by nlinarith)]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hh.le, hh, ht, hk', hs,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ z-618/1000 by linarith)]

/-- Ratio used in the geometric majorant for gap 2m. -/
def ratio (m : ℕ) : ℚ := m / (2*(m:ℚ)+1)

theorem rising {m n : ℕ} (hm : 120 ≤ m) (hn : 25*n ≤ 78*m) :
    (1/400)*e (3*m) n ≤ cube m (ratio m) n ∧
    (1/100)*e (3*m) n ≤ square m (ratio m) n ∧
    (25*n ≤ 28*m → (1/2)*e (3*m) n ≤ square m (ratio m) n) := by
  let h : ℚ := 1/(3*(2*(m:ℚ)+1))
  have hm' : (120:ℚ) ≤ m := by exact_mod_cast hm
  have hn' : (25:ℚ)*n ≤ 78*m := by exact_mod_cast hn
  have hp : 0 < (m:ℚ) := by positivity
  have he := early n (h := h) (by unfold h; positivity)
    (by unfold h; gcongr; linarith) (by unfold h; field_simp; linarith)
  have hf := (normalization (h := h) hp n)
  rw [show ratio m = 3*m*h by unfold ratio h; field_simp, hf.1, hf.2.1]
  have ht := (e_pos (show 0 < 3*(m:ℚ) by positivity) n).le
  refine ⟨?_, ?_, fun hx ↦ ?_⟩
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left he.1 ht
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left he.2.1 ht
  · have hx' : (25:ℚ)*n ≤ 28*m := by exact_mod_cast hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (he.2.2 (by unfold h; field_simp; linarith)) ht

theorem deficit {m n k : ℕ} (hm : 120 ≤ m) (hn : 25*n ≤ 78*m)
    (hk : 250*n ≤ 309*(2*m) + 250*k) :
    -(k:ℚ) / (2*m) * e (2*m) n ≤ cross m (ratio m) n := by
  let h : ℚ := 1/(2*(2*(m:ℚ)+1))
  have ht := transition n (2*m) k (by omega) (by omega) hk
  push_cast at ht
  have hf := (normalization (h := h) (show (0:ℚ) < m by positivity) n)
  rw [show ratio m = 2*m*h by unfold ratio h; field_simp, hf.2.2, mul_comm]
  exact mul_le_mul_of_nonneg_left ht (e_pos (by positivity) _).le
