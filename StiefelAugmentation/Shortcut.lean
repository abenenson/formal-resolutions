module
public import StiefelAugmentation.Obstruction
public import StiefelAugmentation.Rotations

/-! # Strict lower bound and the matching padded curve -/

@[expose] public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

variable {n m p : ℕ}

/-- No common normal exists when the endpoints together use every coordinate. -/
theorem strict_unpadded (hn : p + m = n) (hm : m < p) (z : Normal n p m) :
    productDist (motion hn.le hm z 0) (motion hn.le hm z 1) <
      betaDist 1 (motion hn.le hm z 0) (motion hn.le hm z 1) := by
  by_contra! bad
  let r : Fin p := ⟨m, hm⟩
  have flip : column z 1 r = -column z 0 r := by simp [column_end, r]
  have rest (j : Fin p) (hj : j ≠ r) :
      column z 1 j = column z 0 j ∨ ⟪column z 0 j, column z 1 j⟫ = 0 := by
    have ne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
    rw [column_end, column_start]
    by_cases h : j.val < m
    · right
      simp [ne, h, axis_ne (show j.val ≠ p + j.val by omega)]
    left
    simp [ne, h]
  obtain ⟨w, nz, hw⟩ := spare_direction (sweep hn.le hm z) bad r flip rest
  change ∀ j : Fin p, ⟪w, column z 0 j⟫ = 0 ∧ ⟪w, column z 1 j⟫ = 0 at hw
  apply nz
  ext k
  change w k = 0
  rw [← inner_axis w k.isLt]
  by_cases h : k.val < p
  · simpa using (hw ⟨k.val, h⟩).1
  let j : Fin p := ⟨k.val - p, by omega⟩
  have hj : j.val < m := by dsimp [j]; omega
  have he : p + j.val = k.val := by dsimp [j]; omega
  simpa [column_end, hj, hj.ne, he] using (hw j).2

private lemma turn_speed {u v : Ambient n} (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (h : ⟪u, v⟫ = 0) (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (fun r ↦ turn u v (a * r)) (Icc 0 1) t‖ ^ 2 = a ^ 2 := by
  have d : HasDerivAt (fun r ↦ a * r) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have e := (d.cos.smul_const u).fun_add (d.sin.smul_const v)
  unfold turn
  rw [e.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v, hu, hv, h]
  linarith [congrArg (fun x ↦ x * a ^ 2) (sin_sq_add_cos_sq (a * t))]

private lemma column_angle (hn : p + m ≤ n) (z : Normal n p m) (j : Fin p) :
    angle (column z 0 j) (column z 1 j) =
      if j.val = m then π else if j.val < m then π / 2 else 0 := by
  have nz : axis n j.val ≠ 0 := by
    have h := axis_self (show j.val < n by omega)
    intro e
    simp [e] at h
  rw [column_start, column_end]
  split_ifs with h k
  · rw [← h]
    exact angle_self_neg_of_ne_zero nz
  · exact (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp (axis_ne (by omega))
  exact angle_self nz

private lemma padded_velocity (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m)
    (j : Fin p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖velocity (sweep (Nat.le.step hn) hm (stationary hn)) j t‖ ^ 2 =
      angle (column z 0 j) (column z 1 j) ^ 2 := by
  rw [column_angle hn]
  change ‖derivWithin (fun s ↦ column (stationary hn) s j) (Icc 0 1) t‖ ^ 2 = _
  simp only [column, stationary, base]
  split_ifs
  · exact turn_speed (axis_self (by omega)) (axis_self (by omega)) (axis_ne (by omega)) _ ht
  · exact turn_speed (axis_self (by omega)) (axis_self (by omega)) (axis_ne (by omega)) _ ht
  simp

/-- Simultaneous rotations at constant speeds realize the product bound after padding. -/
theorem padded_length (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) :
    length 1 (sweep (Nat.le.step hn) hm (stationary hn)) =
      productDist (motion hn hm z 0) (motion hn hm z 1) := by
  unfold length
  trans ∫ _t in (0 : ℝ)..1, productDist (motion hn hm z 0) (motion hn hm z 1)
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [speed_one]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ padded_velocity hn hm z j ht)
  simp

lemma pad_start (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) :
    pad 1 (motion hn hm z 0) = motion (Nat.le.step hn) hm (stationary hn) 0 := by
  apply Subtype.ext
  ext j i
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
  · simp [pad, zeroPadMatrix, motion, axis]
  simp [pad, zeroPadMatrix, motion, axis, show n ≠ j.val by omega]

lemma pad_end (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) :
    pad 1 (motion hn hm z 1) = motion (Nat.le.step hn) hm (stationary hn) 1 := by
  apply Subtype.ext
  ext j i
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
  · simp only [pad, zeroPadMatrix, motion, column_end, WithLp.ofLp_toLp, Matrix.of_apply]
    split_ifs <;> simp [axis]
  simp only [pad, zeroPadMatrix, motion, column_end, WithLp.ofLp_toLp, Matrix.of_apply]
  split_ifs with h h'
  · simp [axis, show n ≠ m by omega]
  · simp [axis, show n ≠ p + j.val by omega]
  simp [axis, show n ≠ j.val by omega]

/-- The padded distance equals the product distance of the original columns. -/
theorem padded_distance (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) :
    betaDist 1 (pad 1 (motion hn hm z 0)) (pad 1 (motion hn hm z 1)) =
      productDist (motion hn hm z 0) (motion hn hm z 1) := by
  rw [pad_start, pad_end]
  let c := sweep (Nat.le.step hn) hm (stationary hn)
  apply le_antisymm ((betaDist_le 1 c).trans_eq (padded_length hn hm z))
  refine le_csInf ⟨_, mem_range_self c⟩ ?_
  rintro _ ⟨d, rfl⟩
  have b := productDist_le d le_rfl zero_le_one le_rfl
  rw [d.start, d.finish] at b
  apply le_trans _ b
  apply le_of_eq
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [motion, column_angle hn, column_angle (Nat.le.step hn)]

/-- With these explicit endpoints the extra coordinate removes the obstruction. -/
theorem shorter (hn : p + m = n) (hm : m < p) (z : Normal n p m) :
    betaDist 1 (pad 1 (motion hn.le hm z 0)) (pad 1 (motion hn.le hm z 1)) <
      betaDist 1 (motion hn.le hm z 0) (motion hn.le hm z 1) := by
  rw [padded_distance]
  exact strict_unpadded hn hm z

/-- The padded distance counts m right angles and one straight angle. -/
theorem padded_formula (hn : p + m ≤ n) (hm : m < p) (z : Normal n p m) :
    betaDist 1 (pad 1 (motion hn hm z 0)) (pad 1 (motion hn hm z 1)) =
      π * √(1 + (m : ℝ) / 4) := by
  rw [padded_distance, productDist, ← Real.sqrt_sq pi_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  let i : Fin p := ⟨m, hm⟩
  have count : Finset.univ.filter (fun j : Fin p ↦ j < i) = Finset.Iio i := by
    ext j
    simp
  have step (j : Fin p) :
      angle (column z 0 j) (column z 1 j) ^ 2 =
        (if j = i then π ^ 2 else 0) + (if j < i then (π / 2) ^ 2 else 0) := by
    rw [column_angle hn]
    by_cases e : j = i
    · subst j
      simp [i]
    have h : j.val ≠ m := fun a ↦ e (Fin.ext a)
    simp [e, h, Fin.lt_def, i, ite_pow]
  apply congrArg Real.sqrt
  simp only [motion, step, Finset.sum_add_distrib]
  have one : Finset.univ.filter (fun j : Fin p ↦ j = i) = {i} := by ext; simp
  rw [← Finset.sum_filter, ← Finset.sum_filter, count, one]
  simp [Fin.card_Iio, i]
  ring

end StiefelAugmentation
