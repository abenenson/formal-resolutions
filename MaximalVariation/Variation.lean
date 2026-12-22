module
public import MaximalVariation.Basic

/-! # Exact input variation and a signed seven-site estimate -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Module Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff
namespace PaperLib.MeasureTheory

variable {h : ℝ}

private def cost (h x : ℝ) :=
  if x < -1 then (0 : ℝ) else if x < h - 1 then 2 else if x ≤ 1 - h then 3
  else if x ≤ 1 then 4 else 6

private lemma cost_bounds (h x : ℝ) : 0 ≤ cost h x ∧ cost h x ≤ 6 := by
  unfold cost
  split_ifs <;> norm_num

private lemma cost_step (hh : 0 < h) (hb : h < 1) {x y : ℝ} (hxy : x ≤ y) :
    |collar h y - collar h x| ≤ cost h y - cost h x := by
  simp only [collar, cost, abs_le]
  grind

lemma collar_upper (hh : 0 < h) (hb : h < 1) : eVariationOn (collar h) univ ≤ 6 := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (cost h (u (i+1)) - cost h (u i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (cost_step hh hb (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (cost h (u n) - cost h (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg, Finset.sum_range_sub (fun i ↦ cost h (u i))]
      exact fun i _ ↦ (abs_nonneg _).trans (cost_step hh hb (hu (Nat.le_succ i)))
    _ ≤ 6 := by
      have b := sub_le_self (cost h (u n)) (cost_bounds h (u 0)).1
      simpa using ENNReal.ofReal_le_ofReal (b.trans (cost_bounds h (u n)).2)

/-- Signed changes along six edges give a variation lower bound without ordering the heights. -/
lemma seven (f : ℝ → ℝ) {a b c d e g i : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)
    (h4 : d ≤ e) (h5 : e ≤ g) (h6 : g ≤ i) :
    ENNReal.ofReal (2*f b + 2*f d + 2*f g - f a - 2*f c - 2*f e - f i) ≤
      eVariationOn f univ := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then a else if n = 1 then b else if n = 2 then c
    else if n = 3 then d else if n = 4 then e else if n = 5 then g else i
  have hm : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    unfold u
    grind
  apply le_trans _ (eVariationOn.sum_le (f := f) (n := 6) hm (fun _ ↦ mem_univ _))
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Finset.sum_range_succ, u]
  linarith [le_abs_self (f b - f a), neg_le_abs (f c - f b), le_abs_self (f d - f c),
    neg_le_abs (f e - f d), le_abs_self (f g - f e), neg_le_abs (f i - f g)]

/-- The four jumps cost exactly two, one, one and two. -/
lemma collar_variation (hh : 0 < h) (hb : h < 1) : eVariationOn (collar h) univ = 6 := by
  have b := seven (collar h) (show (-2 : ℝ) ≤ -1 by norm_num) (by norm_num : (-1 : ℝ) ≤ 0)
    le_rfl le_rfl zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
  have a : ¬ (1 : ℝ) ≤ 1 - h := by linarith
  have c : ¬ (2 : ℝ) ≤ 1 - h := by linarith
  have d : 0 ≤ 1 - h := by linarith
  apply le_antisymm (collar_upper hh hb)
  norm_num [collar, a, c, d] at b
  exact b

end PaperLib.MeasureTheory
