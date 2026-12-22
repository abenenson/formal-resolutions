module
public import SubspaceMeasurement.Pairing
public import SubspaceMeasurement.Reduction
public import SubspaceMeasurement.Rounding
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Subspace measurement comparison

Both optima are attained. Their additive comparison gives a uniform factor of two
in Senen-Cerda's Conjecture 5.
-/

public section
noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace SubspaceMeasurement

variable {n r : ℕ}

open scoped Matrix.Norms.L2Operator in
private theorem closed_bases (r : ℕ) : IsClosed (unitary (Mat r) : Set (Mat r)) :=
  isClosed_unitary

open scoped Matrix.Norms.Elementwise in
private theorem compact_bases (r : ℕ) : CompactSpace (unitary (Mat r)) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Mat r) 1).of_isClosed_subset (closed_bases r) ?_
  intro U hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entrywise_sup_norm_bound_of_unitary hu

/-- The supremum in each dimension is a maximum over actual measurement bases. -/
theorem optimum_attained {r : ℕ} (ρ τ : Mat r) :
    ∃ U, score ρ τ U = optimum ρ τ ∧ ∀ W, score ρ τ W ≤ score ρ τ U := by
  let := compact_bases r
  have hc : Continuous (score ρ τ) := by
    unfold score overlap proj
    apply continuous_finsetSum
    intro i _
    apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    apply Continuous.matrix_mul continuous_const
    have hc (j : Fin r) : Continuous (fun U : unitary (Mat r) ↦ proj U j) := by
      exact (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
        continuous_subtype_val.matrix_conjTranspose
    exact ((hc i).matrix_mul continuous_const).matrix_mul (hc i)
  obtain ⟨U, -, hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have h : ∀ W, score ρ τ W ≤ score ρ τ U := fun W ↦ hu (Set.mem_univ W)
  have hg : IsGreatest (Set.range (score ρ τ)) (score ρ τ U) :=
    ⟨⟨U, rfl⟩, Set.forall_mem_range.mpr h⟩
  exact ⟨U, hg.csSup_eq.symm, h⟩

/-- Any basis gives a lower bound on the optimum. -/
theorem score_le (ρ τ : Mat r) (U : unitary (Mat r)) : score ρ τ U ≤ optimum ρ τ := by
  obtain ⟨W, hw, h⟩ := optimum_attained ρ τ
  exact (h U).trans_eq hw

/-- Compressing the measurement gives the quadratic score of equation (34). -/
theorem compress (V : Matrix (Fin n) (Fin r) ℂ) (ρ τ : Mat r) (U : unitary (Mat n)) :
    score (liftState V ρ) (liftState V τ) U =
      ∑ i, quad ρ τ (Vᴴ * proj U i * V) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold quad overlap liftState
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm V]
  simp only [Matrix.mul_assoc]

/-- Compressed projections are positive and sum to the identity. -/
theorem effects (V : Matrix (Fin n) (Fin r) ℂ) (hV : Vᴴ * V = 1)
    (U : unitary (Mat n)) :
    (∀ i, (Vᴴ * proj U i * V).PosSemidef) ∧ ∑ i, Vᴴ * proj U i * V = 1 := by
  constructor
  · intro i
    have h := posSemidef_conjTranspose_mul_self (proj U i)
    rw [(proj_hermitian U i).eq, proj_mul] at h
    exact h.conjTranspose_mul_mul_same V
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_proj, Matrix.mul_one, hV]

/-- The ambient advantage is bounded by the support optimum minus the original overlap. -/
theorem optimum_add_overlap_le {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℂ)
    (hV : Vᴴ * V = 1) (ρ τ : Mat r) (hρ : State ρ) (hτ : State τ) :
    optimum (liftState V ρ) (liftState V τ) + overlap τ ρ ≤ 2 * optimum ρ τ := by
  obtain ⟨U, hu, -⟩ := optimum_attained (liftState V ρ) (liftState V τ)
  obtain ⟨hp, hs⟩ := effects V hV U
  obtain ⟨H, hh, h₁, h₂, hq⟩ := signing ρ τ _ hp Finset.univ
  rw [hs] at h₁ h₂
  obtain ⟨W, hw⟩ := contraction_bound hρ.1 hτ.1 hh h₁ h₂
  rw [← hu, compress]
  exact (add_le_add_left hq _).trans (hw.trans (by gcongr; exact score_le ρ τ W))

/-- Coordinate inclusions exist for all admissible dimensions. -/
theorem inclusion (hn : r ≤ n) :
    ∃ V : Matrix (Fin n) (Fin r) ℂ, Vᴴ * V = 1 := by
  let e := Fin.castLE hn
  refine ⟨(1 : Mat n).submatrix id e, ?_⟩
  rw [conjTranspose_submatrix, conjTranspose_one,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul]
  exact submatrix_one _ (Fin.castLE_injective hn)

/-- A coordinate line supplies a pure state. -/
theorem coordinate_state (i : Fin r) : State (single i i 1 : Mat r) := by
  refine ⟨?_, by simp⟩
  simpa using posSemidef_conjTranspose_mul_self (single i i 1 : Mat r)

private theorem positive_entry {A : Mat r} (ha : State A) : ∃ i, 0 < (A i i).re := by
  by_contra! h
  have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ h i)
  rw [← Complex.re_sum, show (∑ i, A i i) = 1 from ha.2] at hh
  norm_num at hh

private theorem nonzero_direction (ρ τ : Mat r) (hρ : State ρ) (hτ : State τ) :
    ∃ H : Mat r, H.IsHermitian ∧ 0 < quad ρ τ H := by
  obtain ⟨i, hi⟩ := positive_entry hτ
  obtain ⟨j, hj⟩ := positive_entry hρ
  let X : Mat r := single i j 1
  have hx : 0 < overlap τ (X * ρ * Xᴴ) := by
    have h₁ := (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := j))).2
    simp [X, overlap, single_mul_mul_single, trace_mul_single, Complex.mul_re, ← h₁,
      mul_pos hi hj]
  have hy := overlap_nonneg hτ.1 (hρ.1.conjTranspose_mul_mul_same X)
  have hid : quad ρ τ (X + Xᴴ) + quad ρ τ (Complex.I • (X - Xᴴ)) =
      2 * (overlap τ (X * ρ * Xᴴ) + overlap τ (Xᴴ * ρ * X)) := by
    simp only [quad, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul]
    simp only [overlap, mul_neg, trace_neg, Complex.neg_re, sub_mul, mul_sub,
      add_mul, mul_add, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
    ring
  rcases lt_or_ge 0 (quad ρ τ (X + Xᴴ)) with h | h
  · exact ⟨_, by simp [IsHermitian, add_comm], h⟩
  · refine ⟨Complex.I • (X - Xᴴ), ?_, by linarith⟩
    simp [IsHermitian, sub_eq_add_neg, add_comm]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The support score is strictly positive, even for orthogonally supported states. -/
theorem optimum_pos {r : ℕ} (ρ τ : Mat r) (hρ : State ρ) (hτ : State τ) :
    0 < optimum ρ τ := by
  obtain ⟨H, hh, hq⟩ := nonzero_direction ρ τ hρ hτ
  have hn : H ≠ 0 := by
    rintro rfl
    simp [quad, overlap] at hq
  let c := ‖H‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hn' : ‖c • H‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hs : (c • H).IsHermitian := hh.smul (by simp [IsSelfAdjoint])
  have he : IsSelfAdjoint (c • H) := hs
  have h₁ := IsSelfAdjoint.le_algebraMap_norm_self _ he
  have h₂ := IsSelfAdjoint.neg_algebraMap_norm_le_self _ he
  rw [hn', map_one] at h₁ h₂
  obtain ⟨U, hu⟩ := contraction_bound hρ.1 hτ.1 hs (by
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp h₂)
    (sub_nonneg.mpr h₁)
  have hp : 0 < quad ρ τ (c • H) := by
    simpa [quad, overlap] using mul_pos hc (mul_pos hc hq)
  linarith [overlap_nonneg hτ.1 hρ.1, score_le ρ τ U]

private theorem ratio_le (hr : 1 ≤ r) (hn : r ≤ n) {C : ℝ}
    (h : ∀ (V : Matrix (Fin n) (Fin r) ℂ), Vᴴ * V = 1 →
      ∀ ρ τ : Mat r, State ρ → State τ →
        optimum (liftState V ρ) (liftState V τ) ≤ C * optimum ρ τ) : ratio n r ≤ C := by
  obtain ⟨V, hV⟩ := inclusion hn
  have hi := coordinate_state (⟨0, hr⟩ : Fin r)
  refine csSup_le ⟨_, V, _, _, hV, hi, hi, rfl⟩ ?_
  rintro _ ⟨W, ρ, τ, hW, hρ, hτ, rfl⟩
  exact (div_le_iff₀ (optimum_pos ρ τ hρ hτ)).mpr (h W hW ρ τ hρ hτ)

/-- Uniform bound for the worst ratio over states and subspaces. -/
theorem ratio_le_two (n r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) : ratio n r ≤ 2 := by
  refine ratio_le hr hn fun W hW ρ τ hρ hτ ↦ ?_
  have h := optimum_add_overlap_le W hW ρ τ hρ hτ
  have ht := overlap_nonneg hτ.1 hρ.1
  linarith

/-- Senen-Cerda, Conjecture 5, with the absolute constant two. -/
theorem conjecture_five :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n → ratio n r ≤ C :=
  ⟨2, by norm_num, ratio_le_two⟩

private theorem factor {k d F T Q B : ℝ} (hk : 1 ≤ k) (hd : k ≤ d)
    (ht : 0 ≤ T) (hb : 0 ≤ B) (hq : (k + 1) * F - T ≤ k * Q)
    (hp : Q + T ≤ 2 * B) : F ≤ (2 - 2 / (d + 1)) * B := by
  have hk' : 0 < k + 1 := by linarith
  calc
    F ≤ (2 - 2 / (k + 1)) * B := by
      apply le_of_mul_le_mul_left _ hk'
      rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ hk'.ne']
      nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ k)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_left (by norm_num) hk' (by linarith)) _) hb

/-- Pairing at most r² effects gives a strict improvement in each finite dimension. -/
theorem ratio_le_rank (n r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) :
    ratio n r ≤ 2 - 2 / ((r : ℝ) ^ 2 + 1) := by
  refine ratio_le hr hn fun V hV ρ τ hρ hτ ↦ ?_
  obtain ⟨U, hu, -⟩ := optimum_attained (liftState V ρ) (liftState V τ)
  obtain ⟨hp, hs⟩ := effects V hV U
  obtain ⟨t, G, ht, hg, he, hf⟩ := reduce_effects Finset.univ _ (fun i _ ↦ hp i) hρ.1 hτ.1
  rw [hs] at he
  have hk : 1 ≤ t.card := by
    have : NeZero r := ⟨by omega⟩
    apply Finset.card_pos.mpr
    by_contra! h
    simp [h] at he
  obtain ⟨H, hh, h₁, h₂, hq⟩ := paired_signing t G hg ρ τ
  rw [he] at h₁ h₂ hq
  rw [show quad ρ τ 1 = overlap τ ρ by simp [quad]] at hq
  obtain ⟨W, hw⟩ := contraction_bound hρ.1 hτ.1 hh h₁ h₂
  rw [← hu, compress]
  refine hf.trans (factor (by exact_mod_cast hk) (by exact_mod_cast ht)
    (overlap_nonneg hτ.1 hρ.1) (optimum_pos ρ τ hρ hτ).le hq ?_)
  exact hw.trans (by gcongr; exact score_le ρ τ W)

end SubspaceMeasurement
