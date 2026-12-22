module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the three PaperLib definitions: The PaperLib contributors.
Adapted from google-deepmind/formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Combinatorics/Analytic/{GeneratingSeries,ThinnedExp,Pringsheim}.lean.
Imports replaced, definitions regrouped. Multiplier criterion added below.
-/
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! # Thinned exponentials and the positive multiplier criterion -/

@[expose] public section
noncomputable section
open PowerSeries Finset

namespace PowerSeries

/-- Exponential generating function in the normalization of PaperLib. -/
def egf {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / n.factorial) * a n

/-- Denominator of Engbers, Galvin and Smyth. -/
def thinnedExp (R : Type*) [CommRing R] [Algebra ℚ R] (A B : Set ℕ) :
    PowerSeries R := by
  classical
  exact egf fun n ↦
    if n = 0 then 1 else (if n ∈ A then (-1 : R) else 0) + (if n ∈ B then 1 else 0)

/-- Coefficientwise nonnegativity, using the underlying multivariate indexing. -/
class HasNonnegCoeffs {R : Type*} [Zero R] [LE R] (f : PowerSeries R) : Prop where
  apply_single_nonneg : ∀ n : ℕ, 0 ≤ f (Finsupp.single () n)

end PowerSeries

namespace SeriesPositivity

abbrev PS := PowerSeries ℚ
def Pos (f : PS) := ∀ n, 0 ≤ coeff n f
def Below (f g : PS) := ∀ n, coeff n f ≤ coeff n g
def E (x : ℚ) : PS := rescale x (exp ℚ)
def e (x : ℚ) (n : ℕ) := x ^ n / n.factorial
def term (d : ℕ) (x : ℚ) : PS := C x * X ^ d

@[simp] theorem coeff_E (x : ℚ) (n : ℕ) : coeff n (E x) = e x n := by
  simp [E, coeff_rescale, coeff_exp, e, div_eq_mul_inv]

theorem E_mul (x y : ℚ) : E x * E y = E (x + y) := exp_mul_exp_eq_exp_add x y

@[simp] theorem E_zero : E 0 = 1 := by simp [E]

@[simp] theorem coeff_term_mul (d n : ℕ) (x : ℚ) (f : PS) :
    coeff n (term d x * f) = if d ≤ n then x * coeff (n-d) f else 0 := by
  simp [term, mul_assoc, coeff_X_pow_mul', mul_ite]

theorem e_pos {x : ℚ} (hx : 0 < x) (n : ℕ) : 0 < e x n := by
  unfold e
  positivity

theorem e_succ (x : ℚ) (n : ℕ) : e x (n+1) = e x n * x / (n+1) := by
  unfold e
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

variable {f g h : PS}

theorem Pos.add (hf : Pos f) (hg : Pos g) : Pos (f + g) := fun n ↦ by
  rw [map_add]
  exact add_nonneg (hf n) (hg n)

theorem conv (f g : PS) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem Pos.mul (hf : Pos f) (hg : Pos g) : Pos (f*g) := fun n ↦ by
  rw [conv]
  exact sum_nonneg fun i _ ↦ mul_nonneg (hf i) (hg _)

theorem Pos.term {x : ℚ} (d : ℕ) (hx : 0 ≤ x) : Pos (term d x) := fun n ↦ by
  simp only [SeriesPositivity.term, coeff_C_mul, coeff_X_pow]
  split <;> simp [hx]

theorem Pos.one : Pos 1 := fun n ↦ by simp [coeff_one]; split <;> simp

theorem Pos.pow (hf : Pos f) (n : ℕ) : Pos (f^n) := by
  induction n with
  | zero => simpa using Pos.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem Below.sub (hfg : Below f g) : Pos (g-f) := fun n ↦ by
  rw [map_sub]
  exact sub_nonneg.mpr (hfg n)

/-- A nonnegative multiplier gives a criterion stable under decreasing the denominator. -/
theorem multiplier {u : PS} (hu : f*u = 1) (hf : coeff 0 f = 1)
    (hfg : Below f g) (hh : Pos h) (hh0 : coeff 0 h = 1) (hp : Below (g*h) 1) :
    Pos u := by
  let v := 1 - f*h
  have hv : Pos v := by
    have hv' := hp.sub.add (hfg.sub.mul hh)
    convert hv' using 1
    unfold v
    ring
  have h0 : coeff 0 v = 0 := by
    unfold v
    rw [map_sub, conv, sum_range_one, hf, Nat.sub_zero, hh0]
    simp
  have eq : u = h + v*u := by
    unfold v
    rw [sub_mul, one_mul, mul_comm f, mul_assoc h f, hu, mul_one]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [eq, map_add, conv]
    refine add_nonneg (hh n) (sum_nonneg fun i hi ↦ ?_)
    by_cases h : i = 0
    · simp [h, h0]
    exact mul_nonneg (hv i) (ih _ (by simp at hi; omega))

/-- Scaled extremal denominator. The even tail starts at d + 2. -/
def extremal (d : ℕ) (r : ℚ) : PS :=
  PowerSeries.mk fun n ↦ if n < d then e (-r) n else
    if d < n ∧ Even n then e r n else 0

/-- Reciprocal positivity at a single scale. -/
def Good (d : ℕ) : Prop :=
  ∃ r : ℚ, 0 < r ∧ ∀ f u : PS, f*u = 1 → coeff 0 f = 1 → Below f (extremal d r) → Pos u

theorem reduce {A B : Set ℕ} {d : ℕ}
    (ha : ∀ a ∈ A, Odd a) (hb : ∀ b ∈ B, Even b ∧ 0 < b)
    (hd : 0 < d) (all : ∀ k, 1 ≤ k → k < d → k ∈ A ∪ B)
    (gap : d ∉ A ∪ B) (h : Good d) :
    Pos (invOfUnit (thinnedExp ℚ A B) 1) := by
  classical
  obtain ⟨r, hr, good⟩ := h
  let f := thinnedExp ℚ A B
  have h0 : constantCoeff f = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp only [f, thinnedExp, egf, coeff_mk]
    simp
  have hle : Below (rescale r f) (extremal d r) := by
    intro n
    simp only [coeff_rescale, f, thinnedExp, egf, coeff_mk, extremal, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hn := e_pos hr n
    by_cases hz : n = 0
    · subst n
      simp [hd, e]
    have dis : n ∈ A → n ∉ B := fun a b ↦ (Nat.not_even_iff_odd.mpr (ha n a)) (hb n b).1
    by_cases hl : n < d
    · rcases all n (by omega) hl with a | b
      · simp [hz, hl, a, dis a, e, (ha n a).neg_pow, div_eq_mul_inv]
      · have na : n ∉ A := fun a ↦ dis a b
        simp [hz, hl, na, b, e, (hb n b).1.neg_pow, div_eq_mul_inv]
    by_cases b : n ∈ B
    · have na : n ∉ A := fun a ↦ dis a b
      have ne : d ≠ n := by rintro rfl; exact gap (.inr b)
      have lt : d < n := by omega
      simp [hz, hl, na, b, lt, (hb n b).1, e, div_eq_mul_inv]
    simp only [ite_eq_right hz, ite_eq_right hl, ite_eq_right b, add_zero]
    split_ifs <;> simp [e, div_eq_mul_inv] <;> positivity
  have ht := good _ (rescale r (invOfUnit f 1))
    (by rw [← map_mul, mul_invOfUnit f 1 (by simpa using h0), map_one])
    (by simp [h0]) hle
  intro n
  specialize ht n
  rw [coeff_rescale] at ht
  exact nonneg_of_mul_nonneg_right ht (pow_pos hr n)
