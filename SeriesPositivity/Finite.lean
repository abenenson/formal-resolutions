module
public import SeriesPositivity.Coefficients
public import SeriesPositivity.Small

/-! # A reflected certificate for intermediate gaps -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

namespace Finite

def tail (d j l : ℕ) (r b c q : ℚ) : Bool :=
  let v := e r d * floorV r c j j
  decide (c * e (3*r) j + lossA r b l ≤ (1-q)*v) &&
  decide (lossP r b l ≤ e r d * (v - lossW r b l))

def height (d : ℕ) : ℚ := if d = 10 then 10/27 else if d < 24 then 1/3 else 1/10
def rate (d : ℕ) : ℚ := if d = 10 then 58/100 else 2/3

def verify (m : ℕ) : Bool :=
  let d := 2*m
  let j := 3*d/5
  let l := max 48 (2*d+6)
  let b : ℚ := m / ((d : ℚ)+1)
  let c := height d
  let q := rate d
  tail d j l m b c q &&
    testAll (fun n ↦ decide (row d j m b c q n)) (l+d)

theorem sound {m : ℕ} (hm : 5 ≤ m) (h : verify m) : Good (2*m) := by
  let d := 2*m
  let j := 3*d/5
  let l := max 48 (2*d+6)
  let b := (m : ℚ) / (d+1)
  have hr : 0 < (m : ℚ) := by positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1/2 := by unfold b d; push_cast; rw [div_le_iff₀ (by positivity)]; linarith
  have hq : b + rate d * b^2 ≤ rate d := by
    unfold rate
    split
    next h =>
      have hm' : m = 5 := by unfold d at h; omega
      rw [show b = 5/11 by unfold b; rw [h, hm']; norm_num]
      norm_num
    next => nlinarith
  refine Bounds.good (j := j) (b := b) (c := height d) (q := rate d) (even_two_mul _)
    (by omega) hr rfl (by unfold height; split_ifs <;> norm_num)
    (by exact_mod_cast (show j ≤ 3*m by unfold j d; omega))
    (by unfold rate; split <;> norm_num) (by unfold rate; split <;> norm_num) hq ?_
  apply bounds_of_row
  intro n
  change tail d j l m b (height d) (rate d) &&
    testAll (fun i ↦ decide (row d j m b (height d) (rate d) i)) (l+d) at h
  simp only [Bool.and_eq_true, tail, decide_eq_true_eq] at h
  by_cases hn : n < l+d
  · exact of_decide_eq_true (testAll_sound h.2 hn)
  have hl : 3*(m:ℚ) + 6 ≤ l := by exact_mod_cast (show 3*m + 6 ≤ l by unfold l d; omega)
  have h₁ := losses hr hb hl (show l ≤ n by omega)
  have h₂ := losses hr hb hl (show l ≤ n-d by omega)
  have hj : j+d ≤ l := by unfold j l; omega
  change row d j m b (height d) (rate d) n
  simp only [row, shift, floorV, ite_eq_left (show d ≤ n by omega),
    ite_eq_left (show d ≤ n-d by omega), min_eq_right (show j ≤ n by omega),
    min_eq_right (show j ≤ n-d by omega), min_eq_right (show j ≤ n-d-d by omega)]
  simp only [floorV, min_self] at h
  constructor
  · linarith only [h.1.1, h₁.1]
  · linarith only [h.1.2, h₁.2.2, mul_le_mul_of_nonneg_left h₂.2.1 (e_pos hr d).le]
