module
public import TamperedElephant.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Finite histories and integration against an independent fresh row -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

/-- Dependence only on the first n rows. -/
def Past (n : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ w v : Ω, (∀ i, i < n → w i = v i) → f w = f v

variable {n i : ℕ} {f g : Ω → ℝ}

lemma Past.mul (hf : Past n f) (hg : Past n g) : Past n (fun w ↦ f w * g w) :=
  fun w v h ↦ congrArg₂ (· * ·) (hf w v h) (hg w v h)

lemma Past.const (n : ℕ) (c : ℝ) : Past n (fun _ ↦ c) := fun _ _ _ ↦ rfl

lemma past_X (D : Mask) (hi : i < n) : Past n (fun w ↦ X D w i) := by
  intro w v h
  change X D w i = X D v i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [X, X, h 0 hi]
    | succ i =>
      have lt : (v (i + 1)).1.1.val < i + 1 := (v (i + 1)).1.1.isLt
      rw [X.eq_2, X.eq_2, h _ hi, ih _ lt (lt.trans hi)]

lemma past_S (D : Mask) (hn : i ≤ n) : Past n (S D i) := by
  intro w v h
  exact sum_congr rfl fun j hj ↦ past_X D ((mem_range.mp hj).trans_le hn) w v h

private abbrev History (n : ℕ) := ∀ i : ↥(range n), Row i.val

private def hist (n : ℕ) (w : Ω) : History n := fun i ↦ w i.val

private def extend (n : ℕ) (a : History n) : Ω :=
  fun i ↦ if h : i ∈ range n then a ⟨i, h⟩ else ((0, false), false)

private lemma mh (n : ℕ) : Measurable (hist n) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

private lemma Past.factor (hf : Past n f) (w : Ω) : f (extend n (hist n w)) = f w := by
  apply hf
  intro i hi
  simp [extend, hist, hi]

lemma Past.meas (hf : Past n f) : Measurable f := by
  simpa only [Function.comp_def, hf.factor] using
    (measurable_of_countable (f ∘ extend n)).comp (mh n)

lemma Past.int (hf : Past n f) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  have h : Integrable (f ∘ extend n) (μ.map (hist n)) := .of_finite
  simpa only [Function.comp_def, hf.factor] using h.comp_measurable (mh n)

lemma fresh (p l : unitInterval) (n : ℕ) (F : Ω → Row n → ℝ)
    (hF : ∀ r, Past n (fun w ↦ F w r)) :
    (∫ w, F w (w n) ∂law p l) = ∫ w, ∫ r, F w r ∂row p l n ∂law p l := by
  have hi : iIndepFun (fun i (w : Ω) ↦ w i) (law p l) :=
    iIndepFun_infinitePi (P := row p l) (X := fun _ r ↦ r) (fun _ ↦ measurable_id)
  have he : IndepFun (hist n) (fun w ↦ w n) (law p l) := by
    have h := hi.indepFun_finset (range n) {n} (by simp) (fun i ↦ measurable_pi_apply i)
    exact h.comp measurable_id (measurable_pi_apply (⟨n, by simp⟩ : ↥({n} : Finset ℕ)))
  let J := fun w : Ω ↦ (hist n w, w n)
  have hj : Measurable J := (mh n).prodMk (measurable_pi_apply _)
  have hj' : (law p l).map J = ((law p l).map (hist n)).prod (row p l n) := by
    rw [show J = fun w ↦ (hist n w, w n) from rfl,
      he.map_prod_eq_prod_map_map (mh n).aemeasurable (measurable_pi_apply _).aemeasurable]
    unfold law
    rw [Measure.infinitePi_map_eval]
  let G := fun x : History n × Row n ↦ F (extend n x.1) x.2
  have e : ∀ w r, F (extend n (hist n w)) r = F w r := fun w r ↦ (hF r).factor w
  have a := integral_map hj.aemeasurable (measurable_of_countable G).aestronglyMeasurable
    (μ := law p l)
  rw [hj', integral_prod G (.of_finite), integral_map (mh n).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable] at a
  simpa only [G, J, e] using a.symm

end TamperedElephant
