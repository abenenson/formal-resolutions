module
public import SubspaceMeasurement.Refinement

/-! # Unitary coordinates for complete rank-one projective measurements

The range of the column construction consists exactly of the families in
Senen-Cerda, equations (11)–(12).
-/

public section
noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace SubspaceMeasurement

variable {n r : ℕ}

private theorem proj_rank (U : unitary (Mat r)) (i : Fin r) : (proj U i).rank = 1 := by
  classical
  have hu : IsUnit U.val.det := (show IsUnit U.val from Unitary.isUnit_coe).map Matrix.detMonoidHom
  have hv : IsUnit U.valᴴ.det := by rw [det_conjTranspose]; exact hu.star
  rw [proj, rank_mul_eq_left_of_isUnit_det _ _ hv, rank_mul_eq_right_of_isUnit_det _ _ hu,
    ← diagonal_single, rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨i, by simp⟩, fun j ↦ Subtype.ext ?_⟩
  by_contra h
  exact j.2 (Pi.single_eq_of_ne h _)

private theorem different_lines (U : unitary (Mat r)) (i j : Fin r) (h : i ≠ j) :
    proj U i * proj U j = 0 := by
  have hu : U.valᴴ * U.val = 1 := U.property.1
  simp only [proj, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, hu, one_mul,
    ← Matrix.mul_assoc (single i i (1 : ℂ)) (single j j 1), single_mul_single_of_ne _ _ _ _ h,
    zero_mul, mul_zero]

private theorem column_formula (U : Mat r) (i a b : Fin r) :
    (U * (single i i 1 : Mat r) * Uᴴ) a b = U a i * star (U b i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [mul_single_apply_of_ne _ _ _ _ _ hj]
  · simp

private theorem line {P : Mat r} (hh : P.IsHermitian) (hp : P * P = P) (hr : P.rank = 1) :
    ∃ x : Fin r → ℂ, ∀ a b, P a b = x a * star (x b) := by
  classical
  rw [hh.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff] at hr
  obtain ⟨⟨i, hi⟩, hu⟩ := hr
  let d : Fin r → ℂ := fun j ↦ hh.eigenvalues j
  let U : unitary (Mat r) := hh.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Mat r) U
  have he : P = φ (diagonal d) := hh.spectral_theorem
  have hd : diagonal d * diagonal d = diagonal d := by
    apply φ.injective
    change φ (_ * _) = φ _
    rw [map_mul, ← he, hp]
  rw [diagonal_mul_diagonal] at hd
  have ha := congrArg (fun W : Mat r ↦ W i i) hd
  simp only [diagonal_apply_eq] at ha
  have hi' : d i ≠ 0 := by simpa [d] using hi
  have h1 : d i = 1 := mul_left_cancel₀ hi' (ha.trans (mul_one _).symm)
  have hs : d = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · simp [hj, h1]
    rw [Pi.single_eq_of_ne hj]
    have hz : hh.eigenvalues j = 0 := by
      by_contra h
      exact hj (congrArg Subtype.val (hu ⟨j, h⟩))
    simp [d, hz]
  rw [hs, diagonal_single] at he
  refine ⟨fun a ↦ U.val a i, fun a b ↦ ?_⟩
  rw [he]
  exact column_formula U.val i a b

/-- The column parameterization covers exactly the complete rank-one measurements. -/
theorem measurement_bases (P : Fin r → Mat r) :
    (∃ U : unitary (Mat r), P = proj U) ↔
      (∀ i, (P i).IsHermitian ∧ P i * P i = P i ∧ (P i).rank = 1) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1 := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨fun i ↦ ⟨proj_hermitian U i, proj_mul U i, proj_rank U i⟩,
      different_lines U, sum_proj U⟩
  · rintro ⟨h, -, hs⟩
    choose x hx using fun i ↦ line (h i).1 (h i).2.1 (h i).2.2
    let U : Mat r := of fun a i ↦ x i a
    have hu : U ∈ unitary (Mat r) := by
      apply Matrix.mem_unitaryGroup_iff.mpr
      ext a b
      rw [← hs, Matrix.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ (hx i a b).symm
    refine ⟨⟨U, hu⟩, ?_⟩
    funext i
    ext a b
    exact (hx i a b).trans (column_formula U i a b).symm

/-- Every ambient state supported by the range projector is the lift of a support state,
and every lifted state is supported there. -/
theorem supported_iff (V : Matrix (Fin n) (Fin r) ℂ) (hV : Vᴴ * V = 1) (X : Mat n) :
    (State X ∧ V * Vᴴ * X * (V * Vᴴ) = X) ↔ ∃ ρ : Mat r, State ρ ∧ X = liftState V ρ := by
  have tr (ρ : Mat r) : (liftState V ρ).trace = ρ.trace := by
    rw [liftState, trace_mul_cycle, hV, one_mul]
  constructor
  · rintro ⟨hx, hs⟩
    have he : X = liftState V (Vᴴ * X * V) := by
      simpa only [liftState, Matrix.mul_assoc] using hs.symm
    exact ⟨_, ⟨hx.1.conjTranspose_mul_mul_same V, (tr _).symm.trans
      ((congrArg Matrix.trace he.symm).trans hx.2)⟩, he⟩
  · rintro ⟨ρ, hp, rfl⟩
    refine ⟨⟨hp.1.mul_mul_conjTranspose_same V, (tr ρ).trans hp.2⟩, ?_⟩
    simp only [liftState, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

end SubspaceMeasurement
