module
import StiefelAugmentation

/-! # Independent type contracts and dependencies -/
open StiefelAugmentation
open Real

#check (shortcut_of_intermediate : ∀ n p : ℕ, p < n → n < 2 * p →
    ∃ U V : Frame n p, Joined U V ∧
      betaDist 1 (pad 1 U) (pad 1 V) < betaDist 1 U V)

#check (one_row_shortcut : ∃ U V : Frame 3 2, Joined U V ∧
    betaDist 1 (pad 1 U) (pad 1 V) < betaDist 1 U V)

#check (not_rowAugmentationConjecture : ¬ RowAugmentationConjecture)

#check (curve_witness : ∀ n p : ℕ, p < n → n < 2 * p →
    ∃ U V : Frame n p, Nonempty (Curve U V) ∧
      ∃ c : Curve (pad 1 U) (pad 1 V), 0 < length 1 c ∧
        length 1 c = betaDist 1 (pad 1 U) (pad 1 V) ∧
        length 1 c < betaDist 1 U V)

#check (betaDist_matrix : ∀ {n p : ℕ} (β : ℝ) (U V : Frame n p),
    betaDist β U V = sInf (Set.range fun c : Curve U V ↦
      betaCurveLength (Fin n) p β (fun t ↦ asMatrix (c.path t).val)))

#check (speed_bounds : ∀ {n p : ℕ} {U V : Frame n p} {β : ℝ}, 0 < β → β ≤ 1 →
    ∀ (c : Curve U V) (t : ℝ),
      √β * speed 1 c t ≤ speed β c t ∧ speed β c t ≤ speed 1 c t)

#check (length_bounds : ∀ {n p : ℕ} {U V : Frame n p} {β : ℝ}, 0 < β → β ≤ 1 →
    ∀ c : Curve U V, √β * length 1 c ≤ length β c ∧ length β c ≤ length 1 c)

#check (betaDist_bounds : ∀ {n p : ℕ} {U V : Frame n p} {β : ℝ}, 0 < β → β ≤ 1 →
    Nonempty (Curve U V) →
      √β * betaDist 1 U V ≤ betaDist β U V ∧ betaDist β U V ≤ betaDist 1 U V)

#check (shortcut_interval : ∀ n p : ℕ, p < n → n < 2 * p →
    ∃ U V : Frame n p, Joined U V ∧ Nonempty (Curve U V) ∧
      Nonempty (Curve (pad 1 U) (pad 1 V)) ∧
      let a := betaDist 1 (pad 1 U) (pad 1 V)
      let b := betaDist 1 U V
      0 < a ∧ a < b ∧ 0 < (a / b) ^ 2 ∧ (a / b) ^ 2 < 1 ∧
      ∀ β ∈ Set.Ioc ((a / b) ^ 2) 1, 0 < β ∧
        0 < betaDist β (pad 1 U) (pad 1 V) ∧
        betaDist β (pad 1 U) (pad 1 V) < betaDist β U V)

#print axioms StiefelAugmentation.speed_bounds
#print axioms StiefelAugmentation.length_bounds
#print axioms StiefelAugmentation.betaDist_bounds
#print axioms StiefelAugmentation.shortcut_interval
#print axioms StiefelAugmentation.shortcut_of_intermediate
#print axioms StiefelAugmentation.one_row_shortcut
#print axioms StiefelAugmentation.not_rowAugmentationConjecture
#print axioms StiefelAugmentation.curve_witness
#print axioms StiefelAugmentation.betaDist_matrix
#print axioms StiefelAugmentation.trace_form
#print axioms StiefelAugmentation.angle_le_length
#print axioms StiefelAugmentation.productDist_le
#print axioms StiefelAugmentation.limit_thirds
#print axioms StiefelAugmentation.spare_direction
#print axioms StiefelAugmentation.padded_distance
