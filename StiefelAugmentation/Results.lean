module
public import StiefelAugmentation.Shortcut

/-! # One zero row shortens intrinsic Stiefel distance -/

@[expose] public section
open Real InnerProductGeometry Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

noncomputable section
namespace StiefelAugmentation

/-- Every intermediate dimension admits a shortcut at the Euclidean metric. -/
theorem shortcut_of_intermediate (n p : ℕ) (h : p < n) (k : n < 2 * p) :
    ∃ U V : Frame n p, Joined U V ∧
      betaDist 1 (pad 1 U) (pad 1 V) < betaDist 1 U V := by
  let m := n - p
  have hn : p + m = n := by dsimp [m]; omega
  have hm : m < p := by dsimp [m]; omega
  let z := moving hn.le (show 0 < m by dsimp [m]; omega) hm
  exact ⟨_, _, (sweep hn.le hm z).joined, shorter hn hm z⟩

/-- The smallest intermediate pair of dimensions suffices. -/
theorem one_row_shortcut :
    ∃ U V : Frame 3 2, Joined U V ∧
      betaDist 1 (pad 1 U) (pad 1 V) < betaDist 1 U V := by
  exact shortcut_of_intermediate 3 2 (by decide) (by decide)

/-- Negative answer to Conjecture 6.2 of arXiv:2408.07072v1. -/
theorem not_rowAugmentationConjecture : ¬ RowAugmentationConjecture := by
  intro h
  obtain ⟨u, v, joined, strict⟩ := one_row_shortcut
  exact strict.ne' (h 3 2 1 (by decide) (by decide) 1 zero_lt_one le_rfl u v joined)

/-- The two curve spaces are inhabited, and the padded minimum is positive and attained. -/
theorem curve_witness (n p : ℕ) (h : p < n) (k : n < 2 * p) :
    ∃ U V : Frame n p, Nonempty (Curve U V) ∧
      ∃ c : Curve (pad 1 U) (pad 1 V), 0 < length 1 c ∧
        length 1 c = betaDist 1 (pad 1 U) (pad 1 V) ∧
        length 1 c < betaDist 1 U V := by
  let m := n - p
  have hn : p + m = n := by dsimp [m]; omega
  have hm : m < p := by dsimp [m]; omega
  let z := moving hn.le (show 0 < m by dsimp [m]; omega) hm
  have e := padded_distance hn.le hm z
  rw [pad_start, pad_end] at e
  refine ⟨_, _, ⟨sweep hn.le hm z⟩, ?_⟩
  rw [pad_start, pad_end]
  refine ⟨sweep _ _ _, ?_, (padded_length hn.le hm z).trans e.symm, ?_⟩
  · rw [padded_length hn.le hm z]
    apply Real.sqrt_pos.mpr
    refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨⟨m, hm⟩, Finset.mem_univ _, ?_⟩
    let j : Fin p := ⟨m, hm⟩
    have nz := (motion hn.le hm z 0).property.ne_zero j
    change column z 0 j ≠ 0 at nz
    change 0 < angle (column z 0 j) (column z 1 j) ^ 2
    have flip : column z 1 j = -column z 0 j := by simp [j, column_end]
    rw [flip, angle_self_neg_of_ne_zero nz]
    positivity
  rw [padded_length hn.le hm z]
  exact strict_unpadded hn hm z

end StiefelAugmentation
