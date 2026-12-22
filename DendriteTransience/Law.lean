module
public import DendriteTransience.Rates

/-! # Constructing the jump chain from independent random maps -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace DendriteTransience
open DendriteTransience.Tree

lemma P_nonneg (p : Rates) (a b : Tree) : 0 ≤ P p a b :=
  div_nonneg (Q_nonneg _ _ _) (rate_bounds p a).1.le

lemma P_zero (p : Rates) (a b : Tree) (h : b ∉ box (ht a + 1)) : P p a b = 0 := by
  have hz : Q p a b = 0 := by
    by_contra hn
    exact h ((mem_box _ _).2 (edge p a b hn).2.1)
  rw [P, hz, zero_div]

lemma sum_P (p : Rates) (a : Tree) : ∑ b ∈ box (ht a + 1), P p a b = 1 := by
  unfold P
  rw [← sum_div]
  exact div_self (rate_bounds p a).1.ne'

/-- One discrete row of the jump kernel. -/
def row (p : Rates) (a : Tree) : Measure Tree :=
  ∑ b ∈ box (ht a + 1), ENNReal.ofReal (P p a b) • Measure.dirac b

instance row_prob (p : Rates) (a : Tree) : IsProbabilityMeasure (row p a) where
  measure_univ := by
    simp [row]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ P_nonneg p a b), sum_P, ENNReal.ofReal_one]

lemma row_singleton (p : Rates) (a b : Tree) :
    row p a {b} = ENNReal.ofReal (P p a b) := by
  unfold row
  rw [sum_apply, sum_eq_single b]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hb
    simp [P_zero p a b hb]

/-- A fresh transition map at each time, with one independent sample per row. -/
def noise (p : Rates) : Measure (ℕ → Tree → Tree) :=
  Measure.infinitePi fun _ ↦ Measure.infinitePi (row p)

instance noise_prob (p : Rates) : IsProbabilityMeasure (noise p) := by unfold noise; infer_instance

/-- Drop the first coordinate. -/
def shift {α : Type} (w : ℕ → α) (i : ℕ) := w (i + 1)

@[fun_prop] lemma shift_meas {α : Type} [MeasurableSpace α] :
    Measurable (shift (α := α)) := by unfold shift; fun_prop

lemma independent_tail (p : Rates) (a : Tree) :
    IndepFun (fun w ↦ w 0 a) shift (noise p) := by
  have hi : iIndepFun (fun (i : ℕ) (w : ℕ → Tree → Tree) ↦ w i) (noise p) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop)
  have hd : Disjoint ({0} : Set ℕ) (Set.Ioi 0) := by simp
  have h := hi.indepFun_set _ _ hd (by fun_prop)
  exact h.comp (φ := fun f ↦ f ⟨0, rfl⟩ a) (ψ := fun g n ↦ g ⟨n + 1, Nat.succ_pos n⟩)
    (by fun_prop) (by fun_prop)

/-- Read the first map at a and continue from that tree using the tail. -/
def run : ℕ → Tree → (ℕ → Tree → Tree) → Tree
  | 0, a, _ => a
  | n + 1, a, w => run n (w 0 a) (shift w)

@[fun_prop] lemma run_meas (n : ℕ) (a : Tree) : Measurable (run n a) := by
  induction n generalizing a with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun z : (ℕ → Tree → Tree) × Tree ↦ run n z.2 z.1) :=
      measurable_from_prod_countable_left ih
    exact hm.comp (show Measurable (fun w : ℕ → Tree → Tree ↦ (shift w, w 0 a)) by fun_prop)

/-- Entire path started at a. -/
def path (a : Tree) (w : ℕ → Tree → Tree) (n : ℕ) := run n a w

@[fun_prop] lemma path_meas (a : Tree) : Measurable (path a) :=
  Measurable.of_eval (fun n ↦ run_meas n a)

/-- The actual law on infinite tree sequences. -/
def law (p : Rates) (a : Tree) : Measure (ℕ → Tree) := (noise p).map (path a)

instance law_prob (p : Rates) (a : Tree) : IsProbabilityMeasure (law p a) :=
  (Measure.isProbabilityMeasure_map_iff (path_meas a).aemeasurable).2 inferInstance

lemma initial (p : Rates) (a : Tree) : ∀ᵐ w ∂law p a, w 0 = a := by
  apply ae_map_iff (path_meas a).aemeasurable (by measurability) |>.2
  exact ae_of_all _ fun _ ↦ rfl

lemma split_noise (p : Rates) (a b : Tree) (A : Set (ℕ → Tree)) (hA : MeasurableSet A) :
    noise p ({w | w 0 a = b} ∩ (shift ⁻¹' (path b ⁻¹' A))) =
      ENNReal.ofReal (P p a b) * law p b A := by
  have hs : (noise p).map shift = noise p :=
    Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  have he : (noise p).map (fun w ↦ w 0 a) = row p a := by
    rw [show (fun w : ℕ → Tree → Tree ↦ w 0 a) =
      (fun f : Tree → Tree ↦ f a) ∘ (fun w : ℕ → Tree → Tree ↦ w 0) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), noise, Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  have hi := (independent_tail p a).measure_inter_preimage_eq_mul {b} (path b ⁻¹' A)
    (measurableSet_singleton _) ((path_meas b) hA)
  refine hi.trans ?_
  rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton _), he,
    row_singleton, ← Measure.map_apply shift_meas ((path_meas b) hA), hs, law,
    Measure.map_apply (path_meas b) hA]

/-- The transition operator uses a finite box containing the whole row. -/
def step (p : Rates) (f : Tree → ℝ) (a : Tree) :=
  ∑ b ∈ box (ht a + 1), P p a b * f b

lemma first_step (p : Rates) (a : Tree) (A : Set (ℕ → Tree)) (hA : MeasurableSet A) :
    (law p a).real (shift ⁻¹' A) = step p (fun b ↦ (law p b).real A) a := by
  let F := fun b : Tree ↦ {w : ℕ → Tree → Tree | w 0 a = b} ∩ (shift ⁻¹' (path b ⁻¹' A))
  have hF : path a ⁻¹' (shift ⁻¹' A) = ⋃ b, F b := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, F, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_eq_left']
    rfl
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    exact Set.disjoint_left.2 fun w hi hj ↦ hij (hi.1.symm.trans hj.1)
  have hm (b) : MeasurableSet (F b) :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).inter (shift_meas ((path_meas b) hA))
  rw [measureReal_def, law, Measure.map_apply (path_meas a) (shift_meas hA), hF,
    measure_iUnion hd hm, tsum_eq_sum (s := box (ht a + 1))]
  · simp only [F, split_noise p a _ A hA]
    rw [ENNReal.toReal_sum (by intros; finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P_nonneg _ _ _), step, measureReal_def]
  · intro b hb
    simp [F, split_noise p a _ A hA, P_zero p a b hb]

lemma initial_real (p : Rates) (a d : Tree) :
    (law p a).real {w | w 0 = d} = if a = d then 1 else 0 := by
  have he : {w | w 0 = d} =ᵐ[law p a] {w | a = d} := by
    filter_upwards [initial p a] with w hw
    simp [hw]
  rw [measureReal_congr he]
  split <;> simp_all

lemma cylinder_meas (u : ℕ → Tree) (n : ℕ) :
    MeasurableSet {w : ℕ → Tree | ∀ i ≤ n, w i = u i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

/-- Every cylinder has the prescribed probability. -/
theorem cylinders (p : Rates) (a : Tree) : JumpLaw p a (law p a) := by
  refine ⟨inferInstance, fun u n ↦ ?_⟩
  induction n generalizing u a with
  | zero => simpa using initial_real p a (u 0)
  | succ n ih =>
    by_cases ha : a = u 0
    · have he : {w | ∀ i ≤ n + 1, w i = u i} =ᵐ[law p a]
          shift ⁻¹' {w | ∀ i ≤ n, w i = shift u i} := by
        filter_upwards [initial p a] with w hw
        change (∀ i ≤ n + 1, w i = u i) ↔ ∀ i ≤ n, w (i + 1) = u (i + 1)
        exact ⟨fun h i hi ↦ h _ (by omega), fun h i hi ↦ by
          cases i with
          | zero => exact hw.trans ha
          | succ j => exact h j (by omega)⟩
      rw [measureReal_congr he, first_step _ _ _ (cylinder_meas _ _), ite_eq_left ha,
        prod_range_succ', step]
      simp only [ih, mul_ite, mul_zero, sum_ite_eq', shift]
      split
      · rw [ha, mul_comm]
      · rename_i h
        rw [← ha, P_zero p a (u 1) h, mul_zero]
    have he : {w | ∀ i ≤ n + 1, w i = u i} =ᵐ[law p a] (∅ : Set (ℕ → Tree)) := by
      filter_upwards [initial p a] with w hw
      exact ⟨fun h ↦ (ha (hw.symm.trans (h 0 (Nat.zero_le _)))).elim, False.elim⟩
    rw [measureReal_congr he, ite_eq_right ha, measureReal_empty]

/-- Size increases by at most one per jump, simultaneously at every step. -/
theorem path_size (p : Rates) (a : Tree) :
    ∀ᵐ w ∂law p a, ∀ n, nodes (w n) ≤ nodes a + n := by
  apply ae_all_iff.2
  intro n
  induction n generalizing a with
  | zero =>
    filter_upwards [initial p a] with w hw
    simp [hw]
  | succ n ih =>
    let A := {w : ℕ → Tree | ¬nodes (w n) ≤ nodes a + (n + 1)}
    have hm : MeasurableSet A :=
      (measurableSet_le ((measurable_of_countable nodes).comp
        (measurable_pi_apply n)) (measurable_const (a := nodes a + (n + 1)))).compl
    rw [ae_iff]
    change law p a (shift ⁻¹' A) = 0
    rw [← measureReal_eq_zero_iff, first_step _ _ _ hm, step]
    apply sum_eq_zero
    intro b _
    by_cases h : Q p a b = 0
    · simp [P, h]
    have hs : nodes b ≤ nodes a + 1 := by
      rcases (edge p a b h).2.2.2 with h' | h' <;> obtain ⟨e, _⟩ := h' <;> omega
    have hz : law p b A = 0 := by
      apply measure_mono_null _ (ae_iff.mp (ih b))
      intro w hw
      exact fun he ↦ hw (he.trans (by omega))
    simp [measureReal_def, hz]
