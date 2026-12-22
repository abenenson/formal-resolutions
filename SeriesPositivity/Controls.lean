module
public import SeriesPositivity.Finite

/-! # Negative controls for the gap hypothesis and the finite bounds -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

open SeriesPositivity.Finite

/-- Reducing the plateau index to one at gap ten fails the tail test at L = 26. -/
example : tail 10 1 26 5 (5/11) (height 10) (rate 10) = false := by decide +kernel

/-- The intermediate certificate fails below its range. -/
example : verify 4 = false := by decide +kernel

/-- A direct multiplier with an insufficient radius fails. -/
example : Direct.check 8 3 = false := by decide +kernel

/-- The first gap three gives a negative fourth coefficient. -/
theorem odd_gap :
    coeff 4 (invOfUnit (thinnedExp ℚ {1} {2}) 1) = -1/4 := by
  let f := thinnedExp ℚ {1} {2}
  let u := invOfUnit f 1
  have h : f*u = 1 := by
    rw [mul_invOfUnit]
    unfold f
    rw [← coeff_zero_eq_constantCoeff_apply, thinnedExp, egf, coeff_mk]
    simp
  have eq (n : ℕ) := congrArg (coeff n) h
  have h0 := eq 0
  have h1 := eq 1
  have h2 := eq 2
  have h3 := eq 3
  have h4 := eq 4
  norm_num [conv, sum_range_succ, f, thinnedExp, egf, coeff_one, Nat.factorial] at h0 h1 h2 h3 h4
  change coeff 4 u = _
  linarith
