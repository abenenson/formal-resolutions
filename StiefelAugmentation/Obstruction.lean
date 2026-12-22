module
public import StiefelAugmentation.Rigidity

/-! # An antipodal column needs a spare direction -/

@[expose] public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

variable {n p : ℕ} {u v x y : Ambient n}

private lemma quarter (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (h : ⟪u, v⟫ = 0)
    (a : angle u x = π / 6) (b : angle x v = π / 3) :
    x = cos (π / 6) • u + (1 / 2 : ℝ) • v := by
  have ux := inner_eq_cos_angle_of_norm_eq_one hu hx
  have xv := inner_eq_cos_angle_of_norm_eq_one hx hv
  rw [a] at ux
  rw [b, cos_pi_div_three] at xv
  rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, hu, hx, hv, real_inner_comm u x,
    real_inner_comm x v, real_inner_comm u v, h, ux, xv]
  nlinarith [sq_cos_pi_div_six]

private lemma antipodes (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (a : angle u x = π / 3) (b : angle x y = π / 3) (c : angle y (-u) = π / 3) :
    x - y = u ∧ ⟪x + y, u⟫ = 0 ∧ x + y ≠ 0 := by
  have ux := inner_eq_cos_angle_of_norm_eq_one hu hx
  have xy := inner_eq_cos_angle_of_norm_eq_one hx hy
  have yu := inner_eq_cos_angle_of_norm_eq_one hy (show ‖-u‖ = 1 by simpa)
  rw [a, cos_pi_div_three] at ux
  rw [b, cos_pi_div_three] at xy
  rw [c, cos_pi_div_three, inner_neg_right] at yu
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu, hx, hy,
      real_inner_comm u x, real_inner_comm x y, real_inner_comm y u, ux, xy]
    linarith
  · rw [inner_add_left, real_inner_comm u x, ux]
    linarith
  · intro e
    have z := congrArg (fun z ↦ ⟪x, z⟫) e
    simp only [inner_add_right, real_inner_self_eq_norm_sq, hx, xy, inner_zero_right] at z
    norm_num at z

private lemma solve {r a b : ℝ} (hr : r ^ 2 = 3 / 4)
    (e : r * a + 1 / 2 * b = 0) (f : r * b + 1 / 2 * a = 0) : a = 0 ∧ b = 0 := by
  have h : a = 0 := by
    linarith [congrArg (fun x ↦ x * a) hr, congrArg (fun x ↦ r * x) e]
  exact ⟨h, by rw [h] at e; linarith⟩

/-- With one antipodal column and all others fixed or orthogonal to their targets,
attaining the product lower bound as an infimum requires a common normal. -/
theorem spare_direction {U V : Frame n p} (c : Curve U V)
    (h : betaDist 1 U V ≤ productDist U V)
    (i : Fin p) (flip : V.val i = -U.val i)
    (rest : ∀ j, j ≠ i → V.val j = U.val j ∨ ⟪U.val j, V.val j⟫ = 0) :
    ∃ w : Ambient n, w ≠ 0 ∧ ∀ j, ⟪w, U.val j⟫ = 0 ∧ ⟪w, V.val j⟫ = 0 := by
  obtain ⟨X, Y, a, b, d⟩ := limit_thirds c h
  have hi := rigid a b d i
  rw [flip, angle_self_neg_of_ne_zero (U.property.ne_zero i)] at hi
  obtain ⟨diff, ort, nz⟩ := antipodes (U.property.1 i) (X.property.1 i)
    (Y.property.1 i) hi.1 hi.2.1 hi.2.2
  refine ⟨_, nz, fun j ↦ ?_⟩
  by_cases e : j = i
  · simp [e, flip, ort]
  have u := U.property.inner_eq_zero (Ne.symm e)
  have v := V.property.inner_eq_zero (Ne.symm e)
  rw [flip, inner_neg_left, neg_eq_zero] at v
  have x := X.property.inner_eq_zero (Ne.symm e)
  have y := Y.property.inner_eq_zero (Ne.symm e)
  have hj := rigid a b d j
  rcases rest j e with eq | hq
  · rw [eq, angle_self (U.property.ne_zero j), zero_div] at hj
    have ex : X.val j = U.val j := by
      apply sub_eq_zero.mp
      rw [← norm_eq_zero, norm_sub_eq_abs_sub_norm_of_angle_eq_zero
        ((angle_comm _ _).trans hj.1), X.property.1, U.property.1]
      simp
    have ey : Y.val j = U.val j := by
      apply sub_eq_zero.mp
      rw [← norm_eq_zero, norm_sub_eq_abs_sub_norm_of_angle_eq_zero hj.2.2,
        Y.property.1, U.property.1]
      simp
    rw [ex] at x
    rw [ey] at y
    simp [eq, inner_add_left, x, y]
  have q := (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hq
  rw [q, show π / 2 / 3 = π / 6 by ring] at hj
  have xv : angle (X.val j) (V.val j) = π / 3 := by
    linarith [angle_le_angle_add_angle (U.val j) (X.val j) (V.val j),
      angle_le_angle_add_angle (X.val j) (Y.val j) (V.val j), hj.1, hj.2.1, hj.2.2]
  have uy : angle (U.val j) (Y.val j) = π / 3 := by
    linarith [angle_le_angle_add_angle (U.val j) (Y.val j) (V.val j),
      angle_le_angle_add_angle (U.val j) (X.val j) (Y.val j), hj.1, hj.2.1, hj.2.2]
  have ex := quarter (U.property.1 j) (V.property.1 j) (X.property.1 j) hq hj.1 xv
  have ey := quarter (V.property.1 j) (U.property.1 j) (Y.property.1 j)
    ((real_inner_comm _ _).trans hq) ((angle_comm _ _).trans hj.2.2) ((angle_comm _ _).trans uy)
  have aux (z : Ambient n) (hz : ⟪U.val i, z⟫ = 0)
      (h₀ : ⟪X.val i, z⟫ = 0 ∨ ⟪Y.val i, z⟫ = 0) : ⟪X.val i + Y.val i, z⟫ = 0 := by
    rw [← diff, inner_sub_left] at hz
    rw [inner_add_left]
    rcases h₀ with t | t <;> linarith
  have hx := aux _ (by rw [ex]; simp [inner_add_right, real_inner_smul_right, u, v]) (.inl x)
  have hy := aux _ (by rw [ey]; simp [inner_add_right, real_inner_smul_right, u, v]) (.inr y)
  rw [ex, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hx
  rw [ey, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hy
  exact solve sq_cos_pi_div_six hx hy

end StiefelAugmentation
