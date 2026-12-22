module
public import StiefelAugmentation.Product

/-! # Equality forces simultaneous spherical trisection -/

@[expose] public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

variable {n p : ℕ} {U V X Y : Frame n p}

private theorem frame_compact (n p : ℕ) : CompactSpace (Frame n p) := by
  suffices h : IsCompact {u : Fin p → Ambient n | Orthonormal ℝ u} from
    isCompact_iff_compactSpace.mp h
  refine (isCompact_closedBall (0 : Fin p → Ambient n) 1).of_isClosed_subset ?_ ?_
  · simp only [orthonormal_iff_ite, ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  · intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ (hu.1 i).le

private theorem continuous_productDist {T : Type*} [TopologicalSpace T]
    {u v : T → Frame n p} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun t ↦ productDist (u t) (v t) := by
  apply Continuous.sqrt
  refine continuous_finsetSum _ fun j _ ↦ Continuous.pow ?_ _
  have h (a b : Frame n p) :
      angle (a.val j) (b.val j) = arccos ⟪a.val j, b.val j⟫ := by
    simp [angle, a.property.1 j, b.property.1 j]
  simp_rw [h]
  exact (((continuous_apply j).comp hu.subtype_val).inner
    ((continuous_apply j).comp hv.subtype_val)).arccos

/-- Compactness is needed for pairs of frames only. Minimize the longest leg. -/
theorem limit_thirds (c : Curve U V) (h : betaDist 1 U V ≤ productDist U V) :
    ∃ X Y : Frame n p, productDist U X ≤ productDist U V / 3 ∧
      productDist X Y ≤ productDist U V / 3 ∧ productDist Y V ≤ productDist U V / 3 := by
  let := frame_compact n p
  let f := fun z : Frame n p × Frame n p ↦
    max (productDist U z.1) (max (productDist z.1 z.2) (productDist z.2 V))
  have cf : Continuous f :=
    (continuous_productDist continuous_const continuous_fst).max
      ((continuous_productDist continuous_fst continuous_snd).max
        (continuous_productDist continuous_snd continuous_const))
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set (Frame n p × Frame n p)).Nonempty from ⟨(U, V), mem_univ _⟩)
    cf.continuousOn
  have le : 3 * f z ≤ betaDist 1 U V := by
    refine le_csInf ⟨_, mem_range_self c⟩ ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨x, y, a, b, e⟩ := thirds d
    have t : f z ≤ length 1 d / 3 :=
      (hz (mem_univ (x, y))).trans (max_le a (max_le b e))
    linarith
  have b : f z ≤ productDist U V / 3 := by linarith
  exact ⟨z.1, z.2, (max_le_iff.mp b).1, max_le_iff.mp (max_le_iff.mp b).2⟩

private lemma variance {x y z d : ℝ} (hd : 0 ≤ d) (hs : d ≤ x + y + z) :
    0 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) - d ^ 2 ∧
    (3 * (x ^ 2 + y ^ 2 + z ^ 2) - d ^ 2 = 0 → x = d / 3 ∧ y = d / 3 ∧ z = d / 3) := by
  have e := mul_nonneg hd (sub_nonneg.mpr hs)
  constructor
  · nlinarith [sq_nonneg (x - d / 3), sq_nonneg (y - d / 3), sq_nonneg (z - d / 3)]
  intro he
  have t : (x - d / 3) ^ 2 + (y - d / 3) ^ 2 + (z - d / 3) ^ 2 ≤ 0 := by nlinarith
  have a := sq_nonneg (x - d / 3)
  have b := sq_nonneg (y - d / 3)
  have c := sq_nonneg (z - d / 3)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩

/-- Each column traverses exactly one third of its own angle on each leg. -/
theorem rigid (a : productDist U X ≤ productDist U V / 3)
    (b : productDist X Y ≤ productDist U V / 3)
    (c : productDist Y V ≤ productDist U V / 3) (i : Fin p) :
    angle (U.val i) (X.val i) = angle (U.val i) (V.val i) / 3 ∧
    angle (X.val i) (Y.val i) = angle (U.val i) (V.val i) / 3 ∧
    angle (Y.val i) (V.val i) = angle (U.val i) (V.val i) / 3 := by
  let A := fun u v : Frame n p ↦ fun j ↦ angle (u.val j) (v.val j)
  let δ := fun j ↦ 3 * (A U X j ^ 2 + A X Y j ^ 2 + A Y V j ^ 2) - A U V j ^ 2
  have tri (j) : A U V j ≤ A U X j + A X Y j + A Y V j := by
    exact (angle_le_angle_add_angle _ (Y.val j) _).trans
      (add_le_add_left (angle_le_angle_add_angle _ (X.val j) _) _)
  have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ δ j := (variance (angle_nonneg _ _) (tri j)).1
  have eq (u v : Frame n p) : ∑ j, A u v j ^ 2 = productDist u v ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have sum : ∑ j, δ j = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg nn)
    simp only [δ, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, eq]
    have d (u v : Frame n p) : 0 ≤ productDist u v := sqrt_nonneg _
    linarith [pow_le_pow_left₀ (d U X) a 2, pow_le_pow_left₀ (d X Y) b 2,
      pow_le_pow_left₀ (d Y V) c 2]
  exact (variance (angle_nonneg _ _) (tri i)).2
    ((Finset.sum_eq_zero_iff_of_nonneg nn).mp sum i (Finset.mem_univ _))

end StiefelAugmentation
