module
import DendriteTransience
import Mathlib.Tactic.NormNum.RealSqrt

/-! # The strict strip, its lower edge and controls for the jump specification -/

open MeasureTheory
namespace DendriteTransience
open DendriteTransience.Tree

noncomputable def interior : Rates := ⟨1, 8, 4, one_pos, by norm_num, by norm_num⟩

example : 2 * interior.g < interior.b ∧ 3 * interior.g < interior.r ∧
    Supercritical interior ∧ Transience interior := by
  have hs : Supercritical interior := by
    norm_num [Supercritical, interior]
  exact ⟨by norm_num [interior], by norm_num [interior], hs,
    white_region _ (by norm_num [interior]) (by norm_num [interior]) hs⟩

example : ∃ p : Rates, 2 * p.g < p.b ∧ p.r = 3 * p.g ∧ Transience p := by
  let p : Rates := ⟨1, 8, 3, one_pos, by norm_num, by norm_num⟩
  have hb : 2 * p.g < p.b := by norm_num [p]
  have hr : p.r = 3 * p.g := by norm_num [p]
  exact ⟨p, hb, hr, boundary p hb hr⟩

-- Rates below the growth rate are allowed as well.
example : ∃ p : Rates, p.r < p.g ∧ Transience p := by
  let p : Rates := ⟨2, 1, 1, by norm_num, one_pos, one_pos⟩
  exact ⟨p, by norm_num [p], supercritical p (by norm_num [Supercritical, p])⟩

-- The corner of the two boundaries lies outside the theorem.
example : ¬ Supercritical ⟨1, 2, 3, one_pos, by norm_num, by norm_num⟩ := by
  norm_num [Supercritical]

-- Both unary orientations, a missing sibling and the protected root.
example : left tip ≠ right tip ∧ Q interior tip tip = 0 ∧
    P interior tip (left tip) = 1/2 ∧ P interior tip (right tip) = 1/2 ∧
    Q interior (left tip) (fork tip tip) = 8 ∧ Q interior (fork tip tip) (left tip) = 4 := by
  norm_num [P, Q, interior]

-- Concrete two-step positive return. The path law is not absorbing at either end.
example : ∃ u : ℕ → Tree, u 0 = tip ∧ u 1 = left tip ∧ u 2 = tip ∧
    (law interior tip).real {w | ∀ i ≤ 2, w i = u i} = 2/13 := by
  let u := fun i : ℕ ↦ if i = 1 then left tip else tip
  refine ⟨u, rfl, rfl, rfl, ?_⟩
  rw [(cylinders interior tip).2 u 2]
  norm_num [Finset.prod_range_succ, u, P, Q, rate_left, interior]

-- The quantifier over starts includes a genuine non-singleton.
example : ∃ μ : Measure (ℕ → Tree), JumpLaw interior (fork tip (right tip)) μ ∧
    Conservative interior (fork tip (right tip)) μ ∧
    (∀ᵐ w ∂μ, ∀ d : Tree, {n | w n = d}.Finite) := by
  obtain ⟨B, hB, hd⟩ := dirichlet interior (by
    norm_num [Supercritical, interior])
  exact ⟨law interior _, cylinders _ _, conservative _ _, visits_finite _ _ B hB hd⟩

-- False control for counting the initial state as a return.
theorem cannot_escape_at_zero (p : Rates) (μ : Measure (ℕ → Tree)) (h : JumpLaw p tip μ) :
    ¬ 0 < μ.real {w | ∀ n : ℕ, w n ≠ tip} := by
  have := h.1
  have hu : μ.real {w | w 0 = tip} = 1 := by
    simpa using h.2 (fun _ ↦ tip) 0
  have hm : MeasurableSet {w : ℕ → Tree | w 0 = tip} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  apply not_lt.mpr
  refine le_trans (measureReal_mono (s₂ := {w | w 0 = tip}ᶜ) (fun _ hw ↦ hw 0)) ?_
  rw [probReal_compl_eq_one_sub hm, hu, sub_self]
