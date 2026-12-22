module
public import DendriteTransience.Energy
public import DendriteTransience.Law
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # From finite energy to escape and transience -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace DendriteTransience
open DendriteTransience.Tree

lemma step_box (p : Rates) (f : Tree → ℝ) (a : Tree) (k : ℕ) (h : ht a < k) :
    step p f a = ∑ b ∈ box k, P p a b * f b := by
  apply sum_subset (box_mono h)
  intro b _ hb
  rw [P_zero p a b hb, zero_mul]

lemma pairing (p : Rates) (f : Tree → ℝ) (n : ℕ) (hf : ∀ s, n ≤ ht s → f s = 0) :
    energy p (box n) f = ∑ s ∈ box n, mass p s * rate p s * f s * (f s - step p f s) := by
  let d := fun s t ↦ c p s t * f s * (f s - f t)
  have he (s t) : c p s t * (f s - f t)^2 = d s t + d t s := by
    unfold d
    rw [← (balance p s t).1]
    ring
  have hr (s) : ∑ t ∈ box n, d s t = mass p s * rate p s * f s * (f s - step p f s) := by
    by_cases h : n ≤ ht s
    · simp [d, hf s h]
    have hs := lt_of_not_ge h
    have hi (t) : d s t = mass p s * f s * f s * Q p s t -
        mass p s * rate p s * f s * (P p s t * f t) := by
      have hp := (rate_bounds p s).1
      unfold d c P
      field_simp
    simp only [hi, sum_sub_distrib, ← mul_sum, sum_rate p s n hs, ← step_box p f s n hs]
    ring
  unfold energy
  simp only [he, sum_add_distrib]
  rw [sum_comm (f := fun s t ↦ d t s)]
  simp_rw [hr]
  ring

/-- A hit by horizon n includes a visit at time zero. -/
def hit (d : Tree) (n : ℕ) := {w : ℕ → Tree | ∃ i ≤ n, w i = d}

lemma hit_meas (d : Tree) (n : ℕ) : MeasurableSet (hit d n) := by
  simp only [hit, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  by_cases h : i ≤ n
  · simp only [h, true_and]
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  simp [h]

/-- Finite-horizon potential for an arbitrary target. -/
def potential (p : Rates) (d : Tree) (n : ℕ) (a : Tree) := (law p a).real (hit d n)

lemma hit_self (p : Rates) (d : Tree) (n : ℕ) : potential p d n d = 1 := by
  have he : hit d n =ᵐ[law p d] Set.univ := by
    filter_upwards [initial p d] with w hw
    exact iff_of_true ⟨0, Nat.zero_le _, hw⟩ trivial
  exact (measureReal_congr he).trans probReal_univ

lemma hit_next (p : Rates) (d a : Tree) (n : ℕ) (h : a ≠ d) :
    potential p d (n + 1) a = step p (potential p d n) a := by
  have he : hit d (n + 1) =ᵐ[law p a] shift ⁻¹' hit d n := by
    filter_upwards [initial p a] with w hw
    constructor
    · rintro ⟨_ | i, hi, he⟩
      · exact (h (hw.symm.trans he)).elim
      exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨i+1, by omega, he⟩
  exact (measureReal_congr he).trans (first_step p a _ (hit_meas d n))

lemma hit_support (p : Rates) (d : Tree) (n : ℕ) (a : Tree) (ha : ht d + n < ht a) :
    potential p d n a = 0 := by
  induction n generalizing a with
  | zero =>
    have h : a ≠ d := by rintro rfl; omega
    simpa [potential, hit, h] using initial_real p a d
  | succ n ih =>
    rw [hit_next p d a n (by rintro rfl; omega), step]
    apply sum_eq_zero
    intro b _
    by_cases h : Q p a b = 0
    · simp [P, h]
    have := (edge p a b h).1
    rw [ih b (by omega), mul_zero]

lemma hit_energy (p : Rates) (d : Tree) (n k : ℕ) (hk : ht d + n < k) :
    energy p (box k) (potential p d n) ≤
      mass p d * rate p d * (1 - step p (potential p d n) d) := by
  rw [pairing p _ _ (fun s hs ↦ hit_support p d n s (hk.trans_le hs))]
  have hd : d ∈ box k := (mem_box _ _).2 (by omega)
  rw [← add_sum_erase _ _ hd, hit_self, mul_one]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro s hs
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (mul_nonneg (mass_pos _ _).le (rate_bounds _ _).1.le) measureReal_nonneg
  apply sub_nonpos.2
  rw [← hit_next p d s n (mem_erase.mp hs).1]
  refine measureReal_mono ?_
  rintro w ⟨i, hi, he⟩
  exact ⟨i, by omega, he⟩

/-- An infinite sequence avoids d after its initial state. -/
def avoid (d : Tree) := {w : ℕ → Tree | ∀ n, w (n+1) ≠ d}

lemma escape_of_energy (p : Rates) (d : Tree) (L : ℝ) (hL : 0 < L)
    (h : ∀ n, ∃ k, ht d + n < k ∧ 1 ≤ L * energy p (box k) (potential p d n)) :
    1 / (L * (mass p d * rate p d)) ≤ (law p d).real (avoid d) := by
  let A := fun n ↦ (shift ⁻¹' hit d n)ᶜ
  have hm (n) : MeasurableSet (A n) := (shift_meas (hit_meas d n)).compl
  have ha : Antitone A := by
    intro i j hij
    apply Set.compl_subset_compl.mpr
    rintro w ⟨m, hmi, he⟩
    exact ⟨m, hmi.trans hij, he⟩
  have he : avoid d = ⋂ n, A n := by
    ext w
    rw [Set.mem_iInter]
    exact ⟨fun hw _ ⟨i, _, hi⟩ ↦ hw i hi, fun hw i hi ↦ hw i ⟨i, le_rfl, hi⟩⟩
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), he,
    ha.measure_iInter (fun n ↦ (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  apply le_iInf
  intro n
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def,
    probReal_compl_eq_one_sub (shift_meas (hit_meas d n)), first_step _ _ _ (hit_meas d n)]
  obtain ⟨k, hk, hb⟩ := h n
  rw [div_le_iff₀ (mul_pos hL (mul_pos (mass_pos p d) (rate_bounds p d).1))]
  exact hb.trans ((mul_le_mul_of_nonneg_left (hit_energy p d n k hk) hL.le).trans
    (le_of_eq (by unfold potential; ring)))

/-- Quantitative probability of never returning after the first jump. -/
theorem escape (p : Rates) (B : ℝ) (hB : 0 < B) (h : Dirichlet p B) :
    1 / (4 * B * p.g) ≤ (law p tip).real (avoid tip) := by
  obtain ⟨K, hK⟩ := h
  have he : ∀ n, ∃ k, ht tip + n < k ∧
      1 ≤ 4 * B * energy p (box k) (potential p tip n) := by
    intro n
    refine ⟨n + K + 1, by simp only [ht]; omega, ?_⟩
    simpa [hit_self] using hK n (potential p tip n)
      (fun s hs ↦ hit_support p tip n s (by simpa [ht] using hs))
  simpa [mass] using escape_of_energy p tip (4 * B) (by positivity) he

lemma escape_pos (p : Rates) (B : ℝ) (hB : 0 < B) (h : Dirichlet p B) (d : Tree) :
    0 < (law p d).real (avoid d) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨D, hD, hd⟩ := path_bound p d
  have hp := mass_pos p d
  have hr := (rate_bounds p d).1
  refine lt_of_lt_of_le ?_ (escape_of_energy p d (8 * B + 2 * D) (by positivity) ?_)
  · positivity
  intro n
  refine ⟨ht d + n + K + 1, by omega, ?_⟩
  have hf := hK (ht d + n) (potential p d n) (hit_support p d n)
  have hi := hd (ht d + n + K + 1) (by omega) (potential p d n)
  rw [hit_self] at hi
  nlinarith [sq_nonneg (2 * potential p d n tip - 1)]

/-- A visit at a deterministic time, with the subsequent path in A. -/
def visit (d : Tree) (A : Set (ℕ → Tree)) (n : ℕ) :=
  {w : ℕ → Tree | w n = d ∧ (fun i ↦ w (n + i)) ∈ A}

lemma visit_meas (d : Tree) (A : Set (ℕ → Tree)) (n : ℕ) (h : MeasurableSet A) :
    MeasurableSet (visit d A n) :=
  (measurableSet_eq_fun (measurable_pi_apply n) measurable_const).inter
    ((show Measurable (fun w : ℕ → Tree ↦ fun i ↦ w (n + i)) by fun_prop) h)

lemma restart (p : Rates) (a d : Tree) (A : Set (ℕ → Tree)) (h : MeasurableSet A) (n : ℕ) :
    (law p a).real (visit d A n) = (law p a).real {w | w n = d} * (law p d).real A := by
  induction n generalizing a with
  | zero =>
    rw [initial_real]
    by_cases ha : a = d
    · subst a
      rw [ite_eq_left rfl, one_mul]
      apply measureReal_congr
      filter_upwards [initial p d] with w hw
      simp [visit, hw]
    rw [ite_eq_right ha, zero_mul, ← measureReal_empty (μ := law p a)]
    apply measureReal_congr
    filter_upwards [initial p a] with w hw
    simp [visit, hw, ha]
  | succ n ih =>
    have he : visit d A (n + 1) = shift ⁻¹' visit d A n := by
      ext w
      simp [visit, shift, Nat.succ_add]
    rw [he, first_step _ _ _ (visit_meas _ _ _ h)]
    have hm : MeasurableSet {w : ℕ → Tree | w n = d} :=
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    rw [show {w : ℕ → Tree | w (n + 1) = d} = shift ⁻¹' {w | w n = d} from rfl,
      first_step _ _ _ hm, step, step, sum_mul]
    exact sum_congr rfl fun b _ ↦ by rw [ih, mul_assoc]

/-- Disjoint last visits give summability from every start. -/
theorem visits_finite (p : Rates) (a : Tree) (B : ℝ) (hB : 0 < B) (h : Dirichlet p B) :
    ∀ᵐ w ∂law p a, ∀ d : Tree, {n | w n = d}.Finite := by
  apply ae_all_iff.2
  intro d
  have hm : MeasurableSet (avoid d) := by
    simp only [avoid, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl
  have hd : Pairwise (Function.onFun Disjoint (visit d (avoid d))) := by
    have aux (i j : ℕ) (hij : i < j) : Disjoint (visit d (avoid d) i) (visit d (avoid d) j) := by
      apply Set.disjoint_left.2
      intro w hi hj
      apply hi.2 (j-i-1)
      change w (i + (j-i-1+1)) = d
      rw [show i + (j-i-1+1) = j by omega]
      exact hj.1
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (aux i j) (fun hji ↦ (aux j i hji).symm)
  have he (n : ℕ) : law p a (visit d (avoid d) n) =
      law p a {w | w n = d} * law p d (avoid d) := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul]
    exact restart p a d _ hm n
  have hs := measure_ne_top (law p a) (⋃ n, visit d (avoid d) n)
  rw [measure_iUnion hd (fun n ↦ visit_meas d _ n hm)] at hs
  simp_rw [he] at hs
  rw [ENNReal.tsum_mul_right] at hs
  apply ae_finite_setOfPred_mem (s := fun n ↦ {w : ℕ → Tree | w n = d})
  intro ht'
  have hp : law p d (avoid d) ≠ 0 := by
    intro hz
    have := escape_pos p B hB h d
    simp [measureReal_def, hz] at this
  exact hs (by rw [ht', ENNReal.top_mul hp])
