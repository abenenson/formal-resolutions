module
public import DendriteTransience.Rates

/-! # Amplification by disjoint subtree copies -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace DendriteTransience
open DendriteTransience.Tree

/-- Relative mass of the copy with a fixed left child. -/
def scale (p : Rates) (s : Tree) := p.g / (2 * p.r) * (p.b / p.r) * mass p s

lemma scale_pos (p : Rates) (s : Tree) : 0 < scale p s :=
  mul_pos (mul_pos (div_pos p.hg (mul_pos (by norm_num) p.hr)) (div_pos p.hb p.hr))
    (mass_pos p s)

lemma scale_rec (p : Rates) (n : ℕ) :
    ∑ s ∈ box (n + 1), scale p s = p.g / (2 * p.r) * (p.b / p.r) +
      2 * (p.g / (2 * p.r)) * (∑ s ∈ box n, scale p s) +
      (∑ s ∈ box n, scale p s) ^ 2 := by
  rw [sum_box]
  simp only [scale, mass, ← mul_sum, ← sum_mul]
  ring

lemma amplify (p : Rates) (h : Supercritical p) :
    ∃ K : ℕ, 4 ≤ ∑ s ∈ box K, scale p s := by
  let x := p.g / (2 * p.r)
  let y := x * (p.b / p.r)
  have hg := p.hg
  have hr := p.hr
  have hb := p.hb
  have hy : 0 < y := by unfold y x; positivity
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, 0 ≤ z → z + δ ≤ y + 2 * x * z + z ^ 2 := by
    by_cases hx : 1 ≤ 2 * x
    · exact ⟨y, hy, fun z hz ↦ by nlinarith [mul_le_mul_of_nonneg_right hx hz]⟩
    have hl : p.g < p.r := by unfold x at hx; field_simp at hx; linarith
    have hu : (p.r - p.g) ^ 2 < 2 * p.b * p.g := by
      unfold Supercritical at h
      nlinarith [Real.sq_sqrt (show 0 ≤ 2 * p.b * p.g by positivity)]
    refine ⟨y - (1/2 - x)^2, ?_, fun z _ ↦ by nlinarith [sq_nonneg (z - (1/2 - x))]⟩
    unfold y x
    field_simp
    nlinarith
  obtain ⟨δ, hd, hinc⟩ := hδ
  have lower (n : ℕ) : n * δ ≤ ∑ s ∈ box n, scale p s := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul]; exact sum_nonneg fun s _ ↦ (scale_pos p s).le
    | succ n ih =>
      rw [scale_rec, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left ih δ).trans (hinc _ (sum_nonneg fun s _ ↦ (scale_pos p s).le))
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / δ)
  exact ⟨n, ((div_lt_iff₀ hd).mp hn).le.trans (lower n)⟩

lemma energy_nonneg (p : Rates) (A : Finset Tree) (f : Tree → ℝ) : 0 ≤ energy p A f :=
  div_nonneg (sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦
    mul_nonneg (c_nonneg p s t) (sq_nonneg _)) (by norm_num)

lemma fork_sum (n : ℕ) (f : Tree → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (∑ s ∈ box n, ∑ t ∈ box n, f (fork s t)) ≤ ∑ u ∈ box (n + 1), f u := by
  rw [sum_box]
  exact le_add_of_nonneg_of_le (hf _) (le_add_of_nonneg_of_le (sum_nonneg fun _ _ ↦ hf _)
    (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ hf _)))

lemma copies (p : Rates) (f : Tree → ℝ) (k n : ℕ) (h : k ≤ n) :
    ∑ s ∈ box k, scale p s * energy p (box n) (fun t ↦ f (fork s t)) ≤
      energy p (box (n + 1)) f := by
  let e := fun a b ↦ c p a b * (f a - f b)^2
  have he (a b) : 0 ≤ e a b := mul_nonneg (c_nonneg p a b) (sq_nonneg _)
  unfold energy
  simp only [← mul_div_assoc, ← sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans ?_ (fork_sum n (fun a ↦ ∑ b ∈ box (n + 1), e a b)
    (fun _ ↦ sum_nonneg fun _ _ ↦ he _ _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (box_mono h)
    (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ he _ _))
  apply sum_le_sum
  intro s hs
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  refine le_trans ?_ (fork_sum n (e (fork s t)) (he _))
  refine le_trans ?_ (single_le_sum (f := fun u ↦ ∑ v ∈ box n, e (fork s t) (fork u v))
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ he _ _) (box_mono h hs))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  simp only [e, c, mass, Q_fork_right, scale]
  exact le_of_eq (by ring)

lemma prune (p : Rates) (s : Tree) (hs : s ≠ tip) :
    ∃ t, ht t ≤ ht s ∧ nodes t < nodes s ∧ 0 < Q p t s := by
  induction s with
  | tip => contradiction
  | left s ih =>
    by_cases h : s = tip
    · subst s
      exact ⟨tip, by simp [ht], by simp [nodes], by simpa [Q] using p.hg⟩
    obtain ⟨u, hu, hv, hw⟩ := ih h
    exact ⟨left u, by simpa [ht] using hu, by simpa [nodes] using hv, by simpa [Q] using hw⟩
  | right s ih =>
    by_cases h : s = tip
    · subst s
      exact ⟨tip, by simp [ht], by simp [nodes], by simpa [Q] using p.hg⟩
    obtain ⟨u, hu, hv, hw⟩ := ih h
    exact ⟨right u, by simpa [ht] using hu, by simpa [nodes] using hv, by simpa [Q] using hw⟩
  | fork s t _ ih =>
    by_cases h : t = tip
    · subst t
      exact ⟨left s, by simp [ht], by simp [nodes], by simpa [Q] using p.hb⟩
    obtain ⟨u, hu, hv, hw⟩ := ih h
    exact ⟨fork s u, by simp only [ht]; omega, by simpa [nodes] using hv,
      by rwa [Q_fork_right]⟩

lemma path_bound (p : Rates) (s : Tree) :
    ∃ B : ℝ, 0 < B ∧ ∀ n ≥ ht s, ∀ f : Tree → ℝ,
      (f tip - f s)^2 ≤ B * energy p (box n) f := by
  induction s using WellFounded.induction (InvImage.wf nodes Nat.lt_wfRel.wf) with
  | h s ih =>
    by_cases hs : s = tip
    · subst s
      exact ⟨1, one_pos, fun n _ f ↦ by simpa using energy_nonneg p (box n) f⟩
    obtain ⟨t, ht', hlt, hq⟩ := prune p s hs
    obtain ⟨B, hB, hbound⟩ := ih t hlt
    have hc : 0 < c p t s := mul_pos (mass_pos p _) hq
    refine ⟨2 * B + 4 / c p t s, by positivity, fun n hn f ↦ ?_⟩
    have e : c p t s * (f t - f s)^2 ≤ 2 * energy p (box n) f := by
      unfold energy
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      refine le_trans ?_ (single_le_sum (f := fun a ↦
        ∑ b ∈ box n, c p a b * (f a - f b)^2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (c_nonneg _ _ _) (sq_nonneg _))
        ((mem_box t n).2 (ht'.trans hn)))
      exact single_le_sum (f := fun b ↦ c p t b * (f t - f b)^2)
        (fun _ _ ↦ mul_nonneg (c_nonneg _ _ _) (sq_nonneg _)) ((mem_box s n).2 hn)
    have aux : 2 * (f t - f s)^2 ≤ 4 / c p t s * energy p (box n) f := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    nlinarith [hbound n (ht'.trans hn) f, sq_nonneg (f tip - 2 * f t + f s)]

/-- A height induction for finitely supported functions. The padding K and path
constant B depend only on the rates. -/
theorem dirichlet (p : Rates) (h : Supercritical p) : ∃ B, 0 < B ∧ Dirichlet p B := by
  obtain ⟨K, hK⟩ := amplify p h
  choose b hb using path_bound p
  let B := 1 + ∑ s ∈ box K, b (fork s tip)
  have hn : 0 ≤ ∑ s ∈ box K, b (fork s tip) := sum_nonneg fun _ _ ↦ (hb _).1.le
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, K, ?_⟩
  have aux (m : ℕ) (f : Tree → ℝ) (hf : ∀ s, m ≤ ht s → f s = 0) :
      f tip ^ 2 ≤ 4 * B * energy p (box (m + K)) f := by
    induction m generalizing f with
    | zero =>
      rw [hf tip (Nat.zero_le _), zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (energy_nonneg _ _ _)
    | succ m ih =>
      rw [Nat.succ_add]
      let E := energy p (box (m + K + 1)) f
      have he : 0 ≤ E := energy_nonneg _ _ _
      let g := fun s t ↦ f (fork s t)
      have hi (s : Tree) (hs : s ∈ box K) :
          f tip ^ 2 - 2 * B * E ≤ 8 * B * energy p (box (m + K)) (g s) := by
        have ht' : ht (fork s tip) ≤ m + K + 1 := by
          have := (mem_box _ _).mp hs
          simp only [ht]
          omega
        have hb' : b (fork s tip) ≤ B := by
          refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
          exact single_le_sum (f := fun s ↦ b (fork s tip)) (fun _ _ ↦ (hb _).1.le) hs
        have hp := ((hb _).2 _ ht' f).trans (mul_le_mul_of_nonneg_right hb' he)
        have hi' := ih (g s) (fun t ht' ↦ hf _ (by simp only [ht]; omega))
        change (f (fork s tip))^2 ≤ _ at hi'
        change _ ≤ B * E at hp
        nlinarith [sq_nonneg (f tip - 2 * f (fork s tip))]
      have hm := sum_le_sum (s := box K) (fun s hs ↦
        mul_le_mul_of_nonneg_left (hi s hs) (scale_pos p s).le)
      rw [← sum_mul] at hm
      have hsum : (∑ s ∈ box K, scale p s * (8 * B * energy p (box (m + K)) (g s))) ≤
          8 * B * E := by
        have hc := copies p f K (m + K) (by omega)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc
          (show 0 ≤ 8 * B by positivity))
        rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ mul_left_comm _ _ _
      change _ ≤ 4 * B * E
      by_cases hpos : 0 ≤ f tip ^ 2 - 2 * B * E
      · linarith [(mul_le_mul_of_nonneg_right hK hpos).trans (hm.trans hsum)]
      nlinarith [mul_nonneg hB.le he]
  intro n f hf
  rw [show n + K + 1 = n + 1 + K by omega]
  exact aux (n + 1) f hf
