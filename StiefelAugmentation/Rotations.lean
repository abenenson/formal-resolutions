module
public import StiefelAugmentation.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Simultaneous rotations and a moving normal -/

@[expose] public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

variable {n m p i j : ℕ}

/-- Standard coordinate column, zero off the index range. -/
def axis (n i : ℕ) : Ambient n := WithLp.toLp 2 fun k ↦ if k.val = i then 1 else 0

lemma inner_axis (v : Ambient n) (hi : i < n) : ⟪v, axis n i⟫ = v ⟨i, hi⟩ := by
  have h : axis n i = EuclideanSpace.single ⟨i, hi⟩ 1 := by
    ext k
    simp [axis, PiLp.single_apply, Fin.ext_iff]
  rw [h]
  simp [EuclideanSpace.inner_single_right]

lemma axis_self (hi : i < n) : ⟪axis n i, axis n i⟫ = 1 := by
  rw [inner_axis _ hi]
  simp [axis]

lemma axis_ne (h : i ≠ j) : ⟪axis n i, axis n j⟫ = 0 := by
  by_cases hj : j < n
  · rw [inner_axis _ hj]
    simp [axis, Ne.symm h]
  have z : axis n j = 0 := by
    ext k
    simp [axis, show k.val ≠ j by omega]
  simp [z]

/-- Rotation through angle t from u toward v in their coordinate plane. -/
def turn (u v : Ambient n) (t : ℝ) := cos t • u + sin t • v

lemma turn_self {u v : Ambient n} (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (h : ⟪u, v⟫ = 0)
    (t : ℝ) : ⟪turn u v t, turn u v t⟫ = 1 := by
  simp only [turn, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v, hu, hv, h]
  nlinarith [sin_sq_add_cos_sq t]

/-- Quarter turns for the first m columns. The other columns stay still here. -/
def base (n p m j : ℕ) (t : ℝ) :=
  if j < m then turn (axis n j) (axis n (p + j)) (π / 2 * t) else axis n j

lemma base_self (hn : p + m ≤ n) (hj : j < p) (t : ℝ) :
    ⟪base n p m j t, base n p m j t⟫ = 1 := by
  unfold base
  split
  · exact turn_self (axis_self (by omega)) (axis_self (by omega)) (axis_ne (by omega)) _
  exact axis_self (by omega)

lemma base_pair (hi : i < p) (hj : j < p) (h : i ≠ j) (t : ℝ) :
    ⟪base n p m i t, base n p m j t⟫ = 0 := by
  unfold base
  split_ifs <;> simp only [turn, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, axis_ne h, axis_ne (show i ≠ p + j by omega),
    axis_ne (show p + i ≠ j by omega), axis_ne (show p + i ≠ p + j by omega),
    mul_zero, add_zero]

/-- A choice of unit normal to the base frame throughout its motion. -/
structure Normal (n p m : ℕ) where
  vec : ℝ → Ambient n
  smooth : ContDiff ℝ 1 vec
  unit : ∀ t, ⟪vec t, vec t⟫ = 1
  perp : ∀ t j, j < p → ⟪vec t, base n p m j t⟫ = 0

/-- In the original dimension the first quarter-turn plane supplies a moving normal. -/
def moving (hn : p + m ≤ n) (hm : 0 < m) (hp : m < p) : Normal n p m where
  vec t := turn (axis n 0) (axis n p) (π / 2 * t + π / 2)
  smooth := by unfold turn; fun_prop
  unit t := turn_self (axis_self (by omega)) (axis_self (by omega)) (axis_ne (by omega)) _
  perp t j hj := by
    by_cases h : j = 0
    · subst j
      simp only [base, hm, ↓reduceIte, add_zero, turn, cos_add_pi_div_two, sin_add_pi_div_two,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        axis_ne (show 0 ≠ p by omega), axis_ne (show p ≠ 0 by omega),
        axis_self (show 0 < n by omega), axis_self (show p < n by omega)]
      ring
    unfold base
    split <;> simp [turn, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, axis_ne (Ne.symm h), axis_ne (show p ≠ j by omega),
      axis_ne (show 0 ≠ p + j by omega), axis_ne (show p ≠ p + j by omega)]

/-- The added coordinate supplies a constant normal. -/
def stationary (hn : p + m ≤ n) : Normal (n + 1) p m where
  vec _ := axis (n + 1) n
  smooth := contDiff_const
  unit _ := axis_self (by omega)
  perp t j hj := by
    unfold base
    split
    · simp [turn, inner_add_right, real_inner_smul_right, axis_ne (show n ≠ j by omega),
        axis_ne (show n ≠ p + j by omega)]
    exact axis_ne (by omega)

/-- Keep the quarter turns and perform a half turn of column m toward the normal. -/
def column (z : Normal n p m) (t : ℝ) (j : Fin p) :=
  if j.val = m then turn (axis n m) (z.vec t) (π * t) else base n p m j.val t

lemma column_orth (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) (t : ℝ) :
    Orthonormal ℝ (column z t) := by
  have ep : ⟪z.vec t, axis n m⟫ = 0 := by simpa [base] using z.perp t m hm
  have cross (j : Fin p) (hj : j.val ≠ m) :
      ⟪turn (axis n m) (z.vec t) (π * t), base n p m j.val t⟫ = 0 := by
    have e : ⟪axis n m, base n p m j.val t⟫ = 0 := by
      simpa only [base, lt_self_iff_false, ite_false] using
        (base_pair (m := m) (n := n) hm j.isLt (Ne.symm hj) t)
    simp [turn, inner_add_left, real_inner_smul_left, e, z.perp t _ j.isLt]
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    simp only [column, ↓reduceIte]
    split
    · exact turn_self (axis_self (by omega)) (z.unit t) ((real_inner_comm _ _).trans ep) _
    exact base_self hn i.isLt _
  simp only [h, ↓reduceIte]
  unfold column
  split_ifs with hi hj hj
  · exact False.elim (h (Fin.ext (hi.trans hj.symm)))
  · exact cross j hj
  · rw [real_inner_comm]
    exact cross i hi
  exact base_pair i.isLt j.isLt (fun e ↦ h (Fin.ext e)) _

/-- Frame at time t for the chosen normal. -/
def motion (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) (t : ℝ) : Frame n p :=
  ⟨column z t, column_orth hn hm z t⟩

/-- A smooth curve for either choice of normal. -/
def sweep (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) :
    Curve (motion hn hm z 0) (motion hn hm z 1) where
  path := motion hn hm z
  start := rfl
  finish := rfl
  smooth j := by
    change ContDiffOn ℝ 1 (fun t ↦ column z t j) _
    have h := z.smooth
    simp only [column, base, turn]
    split_ifs <;> fun_prop

@[simp] lemma column_start (z : Normal n p m) (j : Fin p) :
    column z 0 j = axis n j.val := by
  unfold column base
  split_ifs with h <;> simp_all [turn]

lemma column_end (z : Normal n p m) (j : Fin p) :
    column z 1 j = if j.val = m then -axis n m
      else if j.val < m then axis n (p + j.val) else axis n j.val := by
  simp [column, base, turn]

end StiefelAugmentation
