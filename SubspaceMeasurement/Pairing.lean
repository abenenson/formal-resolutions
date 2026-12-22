module
public import SubspaceMeasurement.Signing

/-! # Pairing effects before signing

On k effects with sum S and total score F we attain k Q(H) ≥ (k+1) F − Q(S).
Fix opposite signs on a pair and recurse. The average over ordered pairs pays
for the change in the induction bound. This works for both parities.
-/

public section
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace SubspaceMeasurement

variable {n r : ℕ}

private theorem diagonal_variation (ρ τ X : Mat r) :
    variation ρ τ X X = 2 * quad ρ τ X := by
  simp [variation, overlap, quad, mul_add, two_mul]

private theorem swap_variation (ρ τ X Y : Mat r) :
    variation ρ τ X Y = variation ρ τ Y X := by
  simp [variation, add_comm]

private theorem pair_expand (ρ τ S X Y : Mat r) (k F : ℝ) :
    (k - 2) * quad ρ τ (X - Y) +
      ((k - 1) * (F - quad ρ τ X - quad ρ τ Y) - quad ρ τ (S - X - Y)) =
    (k - 1) * F - quad ρ τ S - 2 * quad ρ τ X - 2 * quad ρ τ Y -
      (k - 1) * variation ρ τ X Y + variation ρ τ S X + variation ρ τ S Y := by
  simp only [variation, LinearMap.coe_mk, AddHom.coe_mk, quad, overlap, sub_mul, mul_sub,
    mul_add, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

private theorem good_pair (s : Finset (Fin n)) (E : Fin n → Mat r)
    (ρ τ : Mat r) (hs : 2 < s.card) :
    let F := ∑ i ∈ s, quad ρ τ (E i)
    let S := ∑ i ∈ s, E i
    let k : ℝ := s.card
    ∃ i ∈ s, ∃ j ∈ s.erase i,
      (k - 2) * ((k + 1) * F - quad ρ τ S) ≤ k *
        ((k - 2) * quad ρ τ (E i - E j) +
          ((k - 1) * (F - quad ρ τ (E i) - quad ρ τ (E j)) - quad ρ τ (S - E i - E j))) := by
  intro F S k
  let D := fun i j ↦ (k - 1) * F - quad ρ τ S - 2 * quad ρ τ (E i) -
    2 * quad ρ τ (E j) - (k - 1) * variation ρ τ (E i) (E j) +
    variation ρ τ S (E i) + variation ρ τ S (E j)
  have row (i : Fin n) (hi : i ∈ s) :
      (∑ j ∈ s.erase i, D i j) =
        (k - 1) ^ 2 * F - (k - 1) * quad ρ τ S - 2 * F + 2 * quad ρ τ S +
        2 * quad ρ τ (E i) - variation ρ τ S (E i) := by
    rw [sum_erase_eq_sub hi]
    simp only [D, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← map_sum, diagonal_variation]
    rw [show (∑ j ∈ s, E j) = S from rfl, diagonal_variation, swap_variation ρ τ (E i) S]
    unfold k F
    ring
  have total : (∑ i ∈ s, ∑ j ∈ s.erase i, D i j) =
      (k - 1) * (k - 2) * ((k + 1) * F - quad ρ τ S) := by
    rw [sum_congr rfl row]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← map_sum]
    rw [show (∑ j ∈ s, E j) = S from rfl, diagonal_variation]
    unfold k F
    ring
  simp_rw [pair_expand]
  by_contra! h
  have bad := sum_lt_sum_of_nonempty (show s.Nonempty from card_pos.mp (by omega))
    (fun i hi ↦ sum_lt_sum_of_nonempty (show (s.erase i).Nonempty from
      card_pos.mp (by rw [card_erase_of_mem hi]; omega)) (h i hi))
  have rhs (i : Fin n) (hi : i ∈ s) :
      (∑ _j ∈ s.erase i, (k - 2) * ((k + 1) * F - quad ρ τ S)) =
        (k - 1) * ((k - 2) * ((k + 1) * F - quad ρ τ S)) := by
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one]
  change (∑ i ∈ s, ∑ j ∈ s.erase i, k * D i j) < _ at bad
  rw [sum_congr rfl rhs, sum_const, nsmul_eq_mul] at bad
  simp only [← Finset.mul_sum, total] at bad
  unfold k at bad
  linarith

private theorem combine {X Y S H : Mat r} (ρ τ : Mat r) (hx : X.PosSemidef)
    (hy : Y.PosSemidef) (hh : H.IsHermitian) (hp : 0 ≤ S + H) (hm : 0 ≤ S - H) :
    ∃ R : Mat r, R.IsHermitian ∧ 0 ≤ S + X + Y + R ∧ 0 ≤ S + X + Y - R ∧
      quad ρ τ H + quad ρ τ (X - Y) ≤ quad ρ τ R := by
  have hd := hx.isHermitian.sub hy.isHermitian
  have ha := quad_pair ρ τ H (X - Y)
  have h₁ := add_nonneg hx.nonneg hx.nonneg
  have h₂ := add_nonneg hy.nonneg hy.nonneg
  rcases le_total (quad ρ τ (H - (X - Y))) (quad ρ τ (H + (X - Y))) with h | h
  · refine ⟨_, hh.add hd, ?_, ?_, by linarith⟩
    · convert add_nonneg hp h₁ using 1
      abel
    · convert add_nonneg hm h₂ using 1
      abel
  · refine ⟨_, hh.sub hd, ?_, ?_, by linarith⟩
    · convert add_nonneg hp h₂ using 1
      abel
    · convert add_nonneg hm h₁ using 1
      abel

/-- Signed contraction with improved score obtained by pairing effects. -/
theorem paired_signing (s : Finset (Fin n)) (E : Fin n → Mat r)
    (hp : ∀ i ∈ s, (E i).PosSemidef) (ρ τ : Mat r) :
    ∃ H : Mat r, H.IsHermitian ∧ 0 ≤ (∑ i ∈ s, E i) + H ∧ 0 ≤ (∑ i ∈ s, E i) - H ∧
      (s.card + 1 : ℝ) * (∑ i ∈ s, quad ρ τ (E i)) - quad ρ τ (∑ i ∈ s, E i) ≤
        s.card * quad ρ τ H := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ 2
    · rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h | h | h
      · rw [card_eq_zero.mp h]
        exact ⟨0, by simp [IsHermitian], by simp, by simp, by simp [quad, overlap]⟩
      · obtain ⟨i, rfl⟩ := card_eq_one.mp h
        have hi := hp i (by simp)
        refine ⟨_, hi.isHermitian, by simpa using add_nonneg hi.nonneg hi.nonneg, by simp, ?_⟩
        simp
        linarith
      · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
        have hi := hp i (by simp)
        have hj := hp j (by simp)
        rw [h, sum_pair hij, sum_pair hij]
        have ha := quad_pair ρ τ (E i) (E j)
        push_cast
        rcases le_total (quad ρ τ (E i - E j)) (quad ρ τ (E i + E j)) with h' | h'
        · have hn := add_nonneg hi.nonneg hj.nonneg
          exact ⟨_, hi.isHermitian.add hj.isHermitian, add_nonneg hn hn, by simp, by linarith⟩
        · refine ⟨_, hi.isHermitian.sub hj.isHermitian, ?_, ?_, by linarith⟩
          · convert add_nonneg hi.nonneg hi.nonneg using 1
            abel
          · convert add_nonneg hj.nonneg hj.nonneg using 1
            abel
    obtain ⟨i, hi, j, hj, hg⟩ := good_pair s E ρ τ (by omega)
    let t := (s.erase i).erase j
    have ht : t ⊂ s := (erase_ssubset hj).trans (erase_ssubset hi)
    obtain ⟨H, hh, h₁, h₂, hq⟩ := ih t ht (fun l hl ↦ hp l (ht.1 hl))
    obtain ⟨R, hr, hp', hm', hb⟩ := combine ρ τ (hp i hi) (hp j (mem_of_mem_erase hj))
      hh h₁ h₂
    have hs' : (∑ l ∈ t, E l) + E i + E j = ∑ l ∈ s, E l := by
      unfold t
      rw [sum_erase_eq_sub hj, sum_erase_eq_sub hi]
      abel
    rw [hs'] at hp' hm'
    refine ⟨R, hr, hp', hm', ?_⟩
    have hk : (t.card : ℝ) = s.card - 2 := by
      unfold t
      rw [card_erase_of_mem hj, card_erase_of_mem hi, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hk] at hq
    unfold t at hq
    rw [sum_erase_eq_sub hj, sum_erase_eq_sub hi, sum_erase_eq_sub hj,
      sum_erase_eq_sub hi] at hq
    have hk' : (2 : ℝ) < s.card := by exact_mod_cast Nat.lt_of_not_ge hs
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hk')
    have ha := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) s.card)
    have hc := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (Nat.cast_nonneg s.card) (sub_nonneg.mpr hk'.le))
    linarith only [hg, ha, hc]

end SubspaceMeasurement
