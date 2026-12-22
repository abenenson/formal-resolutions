module
public import TamperedElephant.Drift

/-! # Exact moment recursions and a finite deviation bound -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

/-- First moment for the biased innovation model. -/
def mean (D : Mask) (n : ℕ) := ∫ w, S D n w ∂law half high

/-- Second moment of the position. -/
def second (D : Mask) (p l : unitInterval) (n : ℕ) :=
  ∫ w, S D n w ^ 2 ∂law p l

lemma Past.sq {n : ℕ} {f : Ω → ℝ} (h : Past n f) : Past n (fun w ↦ f w ^ 2) :=
  fun w v e ↦ congrArg (· ^ 2) (h w v e)

lemma second_step (D : Mask) (p l : unitInterval) (n : ℕ) :
    second D p l (n + 1) = second D p l n +
      2 * (∫ w, S D n w * X D w n ∂law p l) + 1 := by
  have h := past_S D (Nat.le_succ n)
  have k := h.mul (past_X D (Nat.lt_succ_self n))
  have e : ∀ w, S D (n + 1) w ^ 2 = S D n w ^ 2 + 2 * (S D n w * X D w n) + 1 := by
    intro w
    rw [S_succ, add_sq, square_X, mul_assoc]
  unfold second
  simp_rw [e]
  have j : Integrable (fun w ↦ S D n w ^ 2 + 2 * (S D n w * X D w n)) (law p l) :=
    (h.sq.int _).add ((k.int _).const_mul _)
  rw [integral_add j (integrable_const _),
    integral_add (h.sq.int _) ((k.int _).const_mul _), integral_const_mul]
  simp

variable {D : Mask}

lemma mean_step (n : ℕ) (hs : D n ⊆ range n) :
    mean D (n + 1) = mean D n + bias D n := by
  unfold mean
  simp_rw [S_succ]
  rw [integral_add ((past_S D (Nat.le_succ n)).int _)
    ((past_X D (Nat.lt_succ_self n)).int _)]
  congr 1
  by_cases h : n = 0
  · subst n
    simp [initial, bias]
  simpa using biased_cross D (Nat.pos_of_ne_zero h) hs (Past.const n 1)

lemma variance_le (hs : ∀ n, D n ⊆ range n) (n : ℕ) :
    second D half high n - mean D n ^ 2 ≤ n := by
  induction n with
  | zero => simp [second, mean, S]
  | succ n ih =>
    have e : (∫ w, S D n w * X D w n ∂law half high) = mean D n * bias D n := by
      by_cases h : n = 0
      · subst n
        simp [S, mean]
      exact biased_cross D (Nat.pos_of_ne_zero h) (hs n) (past_S D le_rfl)
    rw [second_step, e, mean_step n (hs n), Nat.cast_succ]
    nlinarith [sq_nonneg (bias D n)]

lemma centered (D : Mask) (n : ℕ) :
    (∫ w, (S D n w - mean D n) ^ 2 ∂law half high) =
      second D half high n - mean D n ^ 2 := by
  have h := past_S D (le_refl n)
  have e := (h.int (law half high)).mul_const (2 * mean D n)
  have a : ∀ w, (S D n w - mean D n) ^ 2 =
      S D n w ^ 2 - S D n w * (2 * mean D n) + mean D n ^ 2 := by intro w; ring
  simp_rw [a]
  rw [integral_add ((h.sq.int _).sub' e) (integrable_const _),
    integral_sub (h.sq.int _) e, integral_mul_const]
  simp [second, mean]
  ring

lemma deviation (hs : ∀ n, D n ⊆ range n) (n : ℕ) {E : Set Ω} {r : ℝ} (hr : 0 < r)
    (he : ∀ w ∈ E, r ^ 2 ≤ (S D n w - mean D n) ^ 2) :
    (law half high).real E ≤ n / r ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  have h : Past n (fun w ↦ S D n w - mean D n) :=
    fun w v a ↦ congrArg (· - mean D n) (past_S D le_rfl w v a)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (show E ⊆ {w | r ^ 2 ≤ (S D n w - mean D n) ^ 2} from fun _ hw ↦ he _ hw))
      (sq_nonneg r)) ?_
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w ↦ sq_nonneg _)
    (h.sq.int _) _).trans ?_
  rw [centered]
  exact variance_le hs n

end TamperedElephant
