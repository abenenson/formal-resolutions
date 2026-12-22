module
public import DendriteTransience.Basic

/-! # Reversibility and growth of the exit rate -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace DendriteTransience
open DendriteTransience.Tree

@[simp] lemma mem_box (s : Tree) (n : ℕ) : s ∈ box n ↔ ht s ≤ n := by
  induction n generalizing s with
  | zero => cases s <;> simp [box, ht]
  | succ n ih => cases s <;> simp [box, ht, ih, max_le_iff]

lemma box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n :=
  fun _ hs ↦ (mem_box _ _).2 (((mem_box _ _).1 hs).trans h)

lemma sum_box (f : Tree → ℝ) (n : ℕ) :
    ∑ s ∈ box (n + 1), f s = f tip + ((∑ s ∈ box n, f (left s)) +
      ((∑ s ∈ box n, f (right s)) + ∑ s ∈ box n, ∑ t ∈ box n, f (fork s t))) := by
  rw [box, sum_union, sum_union, sum_union, sum_singleton, sum_image, sum_image,
    sum_image, sum_product]
  all_goals simp [disjoint_left, Set.InjOn]
  grind

lemma mass_pos (p : Rates) (s : Tree) : 0 < mass p s := by
  have hr := p.hr
  have hg := p.hg
  have hb := p.hb
  induction s <;> rw [mass] <;> positivity

lemma nodes_pos (s : Tree) : 0 < nodes s := by
  cases s <;> simp [nodes]

@[simp] lemma diag (p : Rates) (s : Tree) : Q p s s = 0 := by
  induction s <;> simp_all [Q]

lemma Q_nonneg (p : Rates) (s t : Tree) : 0 ≤ Q p s t := by
  have hr := p.hr
  have hg := p.hg
  have hb := p.hb
  induction s generalizing t <;> cases t <;> simp [Q] <;>
    repeat' first | apply add_nonneg | split | positivity | solve_by_elim

lemma Q_fork_right (p : Rates) (s t v : Tree) :
    Q p (fork s t) (fork s v) = Q p t v := by simp [Q]

lemma Q_fork_left (p : Rates) (s t u : Tree) :
    Q p (fork s t) (fork u t) = Q p s u := by simp [Q]

lemma edge (p : Rates) (s t : Tree) (h : Q p s t ≠ 0) :
    ht s ≤ ht t + 1 ∧ ht t ≤ ht s + 1 ∧
    mass p s * Q p s t = mass p t * Q p t s ∧
    ((nodes t = nodes s + 1 ∧ Q p t s = p.r) ∨
     (nodes s = nodes t + 1 ∧ Q p s t = p.r)) := by
  have hr := p.hr
  induction s generalizing t with
  | tip =>
    cases t <;> simp [Q] at h
    all_goals
      obtain ⟨rfl, _⟩ := h
      simp [Q, nodes, mass, ht]
      field_simp
  | left s ih =>
    cases t with
    | tip =>
      simp [Q] at h
      obtain ⟨rfl, _⟩ := h
      simp [Q, nodes, mass, ht]
      field_simp
    | fork u v =>
      simp [Q] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [Q, nodes, mass, ht]
      field_simp
    | right _ => simp [Q] at h
    | left t =>
      simp [Q] at h
      obtain ⟨h₁, h₂, he, hq⟩ := ih t h
      simp only [ht, mass, nodes, Q, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff]
      exact ⟨h₁, h₂, by rw [mul_assoc, he, mul_assoc], hq⟩
  | right s ih =>
    cases t with
    | tip =>
      simp [Q] at h
      obtain ⟨rfl, _⟩ := h
      simp [Q, nodes, mass, ht]
      field_simp
    | fork u v =>
      simp [Q] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [Q, nodes, mass, ht]
      field_simp
      simp [Nat.add_comm]
    | left _ => simp [Q] at h
    | right t =>
      simp [Q] at h
      obtain ⟨h₁, h₂, he, hq⟩ := ih t h
      simp only [ht, mass, nodes, Q, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff]
      exact ⟨h₁, h₂, by rw [mul_assoc, he, mul_assoc], hq⟩
  | fork s z ih ik =>
    cases t with
    | tip => simp [Q] at h
    | left u =>
      simp [Q] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [Q, nodes, mass, ht]
      field_simp
    | right u =>
      simp [Q] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [Q, nodes, mass, ht]
      field_simp
      simp [Nat.add_comm]
    | fork u v =>
      by_cases hs : s = u
      · subst u
        rw [Q_fork_right] at h
        obtain ⟨h₁, h₂, he, hq⟩ := ik v h
        rw [Q_fork_right, Q_fork_right]
        simp only [ht, mass, nodes]
        refine ⟨by omega, by omega, by rw [mul_assoc, he]; ring, ?_⟩
        rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact .inl ⟨by omega, hb⟩
        · exact .inr ⟨by omega, hb⟩
      have hv : z = v := by
        by_contra hn
        simp [Q, hs, hn] at h
      subst v
      rw [Q_fork_left] at h
      obtain ⟨h₁, h₂, he, hq⟩ := ih u h
      rw [Q_fork_left, Q_fork_left]
      simp only [ht, mass, nodes]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · linear_combination (p.g / (2 * p.r) * (p.b / p.r) * mass p z) * he
      rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact .inl ⟨by omega, hb⟩
      · exact .inr ⟨by omega, hb⟩

/-- Detailed balance with the larger endpoint formula of Appendix C.4. -/
theorem balance (p : Rates) (s t : Tree) :
    c p s t = c p t s ∧
    (Q p s t ≠ 0 → c p s t = p.r * mass p (if nodes s < nodes t then t else s)) := by
  unfold c
  by_cases h : Q p s t = 0
  · refine ⟨?_, by simp [h]⟩
    by_cases k : Q p t s = 0
    · simp [h, k]
    exact (edge p t s k).2.2.1.symm
  obtain ⟨_, _, he, hq⟩ := edge p s t h
  refine ⟨he, fun _ ↦ ?_⟩
  rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ite_eq_left (by omega), he, hb, mul_comm]
  · rw [ite_eq_right (by omega), hb, mul_comm]

lemma c_nonneg (p : Rates) (s t : Tree) : 0 ≤ c p s t :=
  mul_nonneg (mass_pos p s).le (Q_nonneg p s t)

lemma sum_rate (p : Rates) (s : Tree) (n : ℕ) (hn : ht s < n) :
    ∑ t ∈ box n, Q p s t = rate p s := by
  symm
  apply sum_subset (box_mono hn)
  intro t _ ht'
  by_contra h
  exact ht' ((mem_box _ _).2 (edge p s t h).2.1)

@[simp] lemma rate_tip (p : Rates) : rate p tip = p.g := by
  rw [rate, sum_box]
  simp [Q, ht, box]

lemma rate_left (p : Rates) (s : Tree) :
    rate p (left s) = (if s = tip then p.r else 0) + (rate p s + p.b) := by
  rw [rate, sum_box]
  simp [Q, ht, ite_and, rate]

lemma rate_right (p : Rates) (s : Tree) :
    rate p (right s) = (if s = tip then p.r else 0) + (rate p s + p.b) := by
  rw [rate, sum_box]
  simp [Q, ht, ite_and, rate]

lemma rate_fork (p : Rates) (s t : Tree) :
    rate p (fork s t) = (if t = tip then p.r else 0) +
      ((if s = tip then p.r else 0) + (rate p s + rate p t)) := by
  let n := max (ht s) (ht t) + 1
  have hs : ht s < n := by unfold n; omega
  have ht' : ht t < n := by unfold n; omega
  rw [rate, sum_box, ht, ← sum_rate p s n hs, ← sum_rate p t n ht']
  have h₁ := hs.le
  have h₂ := ht'.le
  unfold n at *
  simp [Q, sum_add_distrib, ite_and, h₁, h₂]

lemma rate_aux (p : Rates) (s : Tree) :
    0 < rate p s ∧ rate p s + (if s = tip then p.r else 0) ≤
      (p.g + p.b + p.r) * nodes s := by
  have hg := p.hg
  have hb := p.hb
  have hr := p.hr
  induction s with
  | tip => simp [nodes, hg]; linarith
  | left s ih | right s ih =>
    simp [rate_left, rate_right, nodes]
    split_ifs at * <;> constructor <;> linarith [ih.1, ih.2]
  | fork s t ih ik =>
    obtain ⟨hkt, hk⟩ := ik
    simp [rate_fork, nodes]
    split_ifs at * <;> constructor <;> linarith [ih.1, ih.2]

/-- Linear rate bound for every tree, with the root protected. -/
theorem rate_bounds (p : Rates) (s : Tree) :
    0 < rate p s ∧ rate p s ≤ (p.g + p.b + p.r) * nodes s := by
  obtain ⟨h, k⟩ := rate_aux p s
  exact ⟨h, le_trans (le_add_of_nonneg_right (by split <;> first | exact p.hr.le | exact le_rfl)) k⟩
