module
public import SeriesPositivity.Multiplier

/-! # Fixed-degree coefficient formulas -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

def entry (x b : ℚ) (n k : ℕ) : ℚ := if k ≤ n then b^k * e x (n-k) else 0

def cube (r b : ℚ) (n : ℕ) :=
  let u := entry (3*r) b n
  e (3*r) n - 3*u 1 + 5*u 3 - 3*u 5 - u 6

def square (r b : ℚ) (n : ℕ) :=
  let u := entry (3*r) b n
  e (3*r) n - 2*u 1 - u 2 + 2*u 3 + u 4

def cross (r b : ℚ) (n : ℕ) :=
  let u := entry (2*r) b n
  e (2*r) n - u 1 - 2*u 2 + u 3 + u 4

variable {r b : ℚ} {n : ℕ}

theorem coeff_entry (x b : ℚ) (n k : ℕ) :
    coeff n (Z b ^ k * E x) = entry x b n k := by
  rw [Z_pow, coeff_term_mul, coeff_E, entry]

theorem coeff_A (r b : ℚ) (n : ℕ) : coeff n (A r b) = cube r b n := by
  have h : A r b = E (3*r) - 3 * (Z b ^ 1 * E (3*r)) + 5 * (Z b ^ 3 * E (3*r))
      - 3 * (Z b ^ 5 * E (3*r)) - Z b ^ 6 * E (3*r) := by unfold A N D; ring
  rw [h]
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_E, coeff_entry, cube]

theorem coeff_W (r b : ℚ) (n : ℕ) : coeff n (W r b) = square r b n := by
  have h : W r b = E (3*r) - 2 * (Z b ^ 1 * E (3*r)) - Z b ^ 2 * E (3*r)
      + 2 * (Z b ^ 3 * E (3*r)) + Z b ^ 4 * E (3*r) := by unfold W N D; ring
  rw [h]
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_E, coeff_entry, square]

theorem coeff_P (r b : ℚ) (n : ℕ) : coeff n (P r b) = cross r b n := by
  have h : P r b = E (2*r) - Z b ^ 1 * E (2*r) - 2 * (Z b ^ 2 * E (2*r))
      + Z b ^ 3 * E (2*r) + Z b ^ 4 * E (2*r) := by unfold P N D; ring
  rw [h]
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_E, coeff_entry, cross]

theorem e_anti {x : ℚ} {m : ℕ} (hx : 0 < x) (hm : x ≤ m+1) (h : m ≤ n) :
    e x n ≤ e x m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply le_trans _ ih
    rw [e_succ, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hm.trans (by gcongr)) (e_pos hx _).le

theorem entry_nn {x : ℚ} (hx : 0 < x) (hb : 0 ≤ b) (n k : ℕ) : 0 ≤ entry x b n k := by
  unfold entry
  split
  · exact mul_nonneg (by positivity) (e_pos hx _).le
  · exact le_rfl

/-- The two inequalities in scalar form. -/
def row (d j : ℕ) (r b c q : ℚ) (n : ℕ) : Prop :=
  c * e (3*r) (min n j) ≤ cube r b n +
    shift d r (fun k ↦ (1-q) * floorV r c j k) n ∧
  0 ≤ cross r b n +
    shift d r (fun k ↦ square r b k + shift d r (floorV r c j) k) n

instance (d j : ℕ) (r b c q : ℚ) (n : ℕ) : Decidable (row d j r b c q n) := by
  unfold row
  infer_instance

theorem bounds_of_row {d j : ℕ} {c q : ℚ}
    (h : ∀ n, row d j r b c q n) : Bounds d j r b c q where
  first i := by rw [coeff_A]; exact (h i).1
  second i := by simp only [coeff_P, coeff_W]; exact (h i).2

def lossA (r b : ℚ) (n : ℕ) :=
  let u := entry (3*r) b n
  3*u 1 + 3*u 5 + u 6

def lossW (r b : ℚ) (n : ℕ) :=
  let u := entry (3*r) b n
  2*u 1 + u 2

def lossP (r b : ℚ) (n : ℕ) :=
  let u := entry (2*r) b n
  u 1 + 2*u 2

theorem losses {l : ℕ} (hr : 0 < r) (hb : 0 ≤ b) (hl : 3*r + 6 ≤ l)
    (hn : l ≤ n) :
    -lossA r b l ≤ cube r b n ∧ -lossW r b l ≤ square r b n ∧
      -lossP r b l ≤ cross r b n := by
  have le (x : ℚ) (hx : 0 < x) (hx' : x ≤ 3*r) (k : ℕ) (hk : k ≤ 6) :
      entry x b n k ≤ entry x b l k := by
    have hl' : 6 ≤ l := by exact_mod_cast (show (6:ℚ) ≤ l by linarith)
    simp only [entry, ite_eq_left (show k ≤ l by omega), ite_eq_left (show k ≤ n by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply e_anti hx _ (Nat.sub_le_sub_right hn k)
    rw [Nat.cast_sub (by omega)]
    have hk' : (k : ℚ) ≤ 6 := by exact_mod_cast hk
    linarith
  have a := le (3*r) (by positivity) le_rfl
  have p := le (2*r) (by positivity) (by linarith)
  have ha := entry_nn (show 0 < 3*r by positivity) hb n
  have hp := entry_nn (show 0 < 2*r by positivity) hb n
  unfold lossA lossW lossP cube square cross
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linarith [a 1 (by decide), a 5 (by decide), a 6 (by decide), ha 3,
      e_pos (show 0 < 3*r by positivity) n]
  · linarith [a 1 (by decide), a 2 (by decide), ha 3, ha 4, e_pos (show 0 < 3*r by positivity) n]
  · linarith [p 1 (by decide), p 2 (by decide), hp 3, hp 4, e_pos (show 0 < 2*r by positivity) n]
