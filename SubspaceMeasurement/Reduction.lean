module
public import SubspaceMeasurement.Signing

/-! # Sparsifying a positive resolution of the identity

Real dependence lets us move the effect weights along a segment. We choose the direction
with nonnegative first variation and continue until a weight vanishes.
-/

public section
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace SubspaceMeasurement

variable {n r : ℕ}

private theorem relation (s : Finset (Fin n)) (E : Fin n → Mat r)
    (hp : ∀ i ∈ s, (E i).PosSemidef) (hs : r ^ 2 < s.card) :
    ∃ a : Fin n → ℝ, (∑ i ∈ s, a i • E i) = 0 ∧ ∃ i ∈ s, 0 < a i := by
  have hd : ¬ LinearIndepOn ℂ E s := by
    intro h
    have h' := h.fintype_card_le_finrank
    simp [Mat, Module.finrank_matrix] at h'
    exact hs.not_ge (by simpa [sq] using h')
  rw [linearIndepOn_finset_iff] at hd
  push Not at hd
  obtain ⟨b, hb, j, hj, hn⟩ := hd
  let z := fun i ↦ (b j)⁻¹ * b i
  have hz : (∑ i ∈ s, z i • E i) = 0 := by
    simp only [z, mul_smul, ← Finset.smul_sum, hb, smul_zero]
  have hc := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_sum, conjTranspose_zero] at hc
  refine ⟨fun i ↦ 2 * (z i).re, ?_, j, hj, by simp [z, hn]⟩
  have heq := congrArg₂ (· + ·) hz hc
  rw [add_zero, ← sum_add_distrib] at heq
  refine Eq.trans ?_ heq
  refine sum_congr rfl fun i hi ↦ ?_
  rw [conjTranspose_smul, (hp i hi).isHermitian.eq, ← add_smul]
  have he : z i + star (z i) = ((2 * (z i).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul, ← starRingEnd_apply]
  rw [he, Complex.coe_smul]

private theorem direction (s : Finset (Fin n)) (E : Fin n → Mat r)
    (hp : ∀ i ∈ s, (E i).PosSemidef) (hs : r ^ 2 < s.card) (ρ τ : Mat r) :
    ∃ a : Fin n → ℝ, (∑ i ∈ s, a i • E i) = 0 ∧ (∃ i ∈ s, 0 < a i) ∧
      ∑ i ∈ s, a i * quad ρ τ (E i) ≤ 0 := by
  obtain ⟨a, ha, he⟩ := relation s E hp hs
  rcases le_or_gt (∑ i ∈ s, a i * quad ρ τ (E i)) 0 with h | h
  · exact ⟨a, ha, he, h⟩
  refine ⟨fun i ↦ -a i, by simp [ha], ?_, by simpa [sum_neg_distrib] using h.le⟩
  by_contra! hn
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun i hi ↦ ((hp i hi).smul (neg_nonpos.mp (hn i hi))).nonneg)).mp ha
  refine h.ne (sum_eq_zero fun i hi ↦ ?_).symm
  by_cases hi' : a i = 0
  · simp [hi']
  have hE := (smul_eq_zero.mp (hz i hi)).resolve_left hi'
  simp [hE, quad, overlap]

private theorem step (s : Finset (Fin n)) (E : Fin n → Mat r)
    (hp : ∀ i ∈ s, (E i).PosSemidef) (hs : r ^ 2 < s.card)
    {ρ τ : Mat r} (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) :
    ∃ (j : Fin n) (G : Fin n → Mat r), j ∈ s ∧ G j = 0 ∧
      (∀ i ∈ s, (G i).PosSemidef) ∧ (∑ i ∈ s, G i) = ∑ i ∈ s, E i ∧
      ∑ i ∈ s, quad ρ τ (E i) ≤ ∑ i ∈ s, quad ρ τ (G i) := by
  obtain ⟨a, ha, ⟨k, hk, hk'⟩, hq⟩ := direction s E hp hs ρ τ
  obtain ⟨j, hj, hm⟩ := exists_max_image s a ⟨k, hk⟩
  have hj' := hk'.trans_le (hm k hk)
  let c := (a j)⁻¹
  have hc : 0 < c := inv_pos.mpr hj'
  let G := fun i ↦ (1 - c * a i) • E i
  refine ⟨j, G, hj, by simp [G, c, hj'.ne'], ?_, ?_, ?_⟩
  · intro i hi
    apply (hp i hi).smul
    rw [sub_nonneg, inv_mul_le_iff₀ hj', mul_one]
    exact hm i hi
  · simp only [G, sub_smul, one_smul, sum_sub_distrib, mul_smul, ← smul_sum, ha,
      smul_zero, sub_zero]
  calc
    _ ≤ ∑ i ∈ s, quad ρ τ (E i) - 2 * c * ∑ i ∈ s, a i * quad ρ τ (E i) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * c by positivity) hq]
    _ ≤ _ := by
      rw [Finset.mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      have h := quad_nonneg hρ hτ (hp i hi).isHermitian
      have he : quad ρ τ (G i) = (1 - c * a i) ^ 2 * quad ρ τ (E i) := by
        simp [G, quad, overlap, sq, mul_assoc]
      rw [he]
      nlinarith [mul_nonneg (sq_nonneg (c * a i)) h]

/-- At most r² effects suffice for the quadratic objective, without a loss in score. -/
theorem reduce_effects (s : Finset (Fin n)) (E : Fin n → Mat r)
    (hp : ∀ i ∈ s, (E i).PosSemidef) {ρ τ : Mat r}
    (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) :
    ∃ (t : Finset (Fin n)) (G : Fin n → Mat r), t.card ≤ r ^ 2 ∧
      (∀ i ∈ t, (G i).PosSemidef) ∧ (∑ i ∈ t, G i) = ∑ i ∈ s, E i ∧
      ∑ i ∈ s, quad ρ τ (E i) ≤ ∑ i ∈ t, quad ρ τ (G i) := by
  induction s using Finset.strongInductionOn generalizing E with
  | _ s ih =>
    rcases le_or_gt s.card (r ^ 2) with hs | hs
    · exact ⟨s, E, hs, hp, rfl, le_rfl⟩
    obtain ⟨j, G, hj, hz, hg, he, hq⟩ := step s E hp hs hρ hτ
    obtain ⟨t, F, ht, hf, he', hq'⟩ := ih (s.erase j) (erase_ssubset hj) G
      (fun i hi ↦ hg i (mem_of_mem_erase hi))
    rw [sum_erase_eq_sub hj, hz, sub_zero] at he'
    rw [sum_erase_eq_sub hj, hz, show quad ρ τ 0 = 0 by simp [quad, overlap], sub_zero] at hq'
    exact ⟨t, F, ht, hf, he'.trans he, hq.trans hq'⟩

end SubspaceMeasurement
