module
import StiefelAugmentation

/-! # Explicit endpoints, two actual curves and the padded length in dimension three -/

open StiefelAugmentation Real InnerProductGeometry

noncomputable section

private def z : Normal 3 2 1 := moving (by decide) (by decide) (by decide)
private def U := motion (by decide) (by decide) z 0
private def V := motion (by decide) (by decide) z 1

example : U.val 0 = axis 3 0 ∧ U.val 1 = axis 3 1 ∧
    V.val 0 = axis 3 2 ∧ V.val 1 = -axis 3 1 := by
  norm_num [U, V, motion, column_end]

example : Joined U V ∧ Nonempty (Curve U V) ∧ Nonempty (Curve (pad 1 U) (pad 1 V)) := by
  let c : Curve U V := sweep _ _ z
  refine ⟨c.joined, ⟨c⟩, ?_⟩
  unfold U V
  rw [pad_start, pad_end]
  exact ⟨sweep _ _ _⟩

example : 0 < betaDist 1 (pad 1 U) (pad 1 V) ∧
    betaDist 1 (pad 1 U) (pad 1 V) = √((π / 2) ^ 2 + π ^ 2) ∧
    betaDist 1 (pad 1 U) (pad 1 V) < betaDist 1 U V := by
  refine ⟨?_, ?_, shorter (by decide) (by decide) z⟩
  all_goals
    unfold U V
    rw [padded_distance]
    have h : axis 3 1 ≠ 0 := by
      intro e
      have a := axis_self (show 1 < 3 by decide)
      simp [e] at a
    have q := (inner_eq_zero_iff_angle_eq_pi_div_two (axis 3 0) (axis 3 2)).mp
      (axis_ne (by decide))
    norm_num [productDist, motion, Fin.sum_univ_two, column_end, q,
      angle_self_neg_of_ne_zero h]
  positivity

-- The interval contains its right endpoint and has nonempty interior for the same pair.
example (n p : ℕ) (h : p < n) (k : n < 2 * p) :
    ∃ X Y : Frame n p, Joined X Y ∧
      let a := betaDist 1 (pad 1 X) (pad 1 Y)
      let b := betaDist 1 X Y
      0 < b ∧ (Set.Ioc ((a / b) ^ 2) 1).Nonempty ∧ (Set.Ioo ((a / b) ^ 2) 1).Nonempty ∧
      ∀ β ∈ Set.Ioc ((a / b) ^ 2) 1, betaDist β (pad 1 X) (pad 1 Y) < betaDist β X Y := by
  obtain ⟨X, Y, joined, _, _, ha, hab, _, high, strict⟩ := shortcut_interval n p h k
  exact ⟨X, Y, joined, ha.trans hab, ⟨1, high, le_rfl⟩, Set.nonempty_Ioo.mpr high,
    fun β hβ ↦ (strict β hβ).2.2⟩
