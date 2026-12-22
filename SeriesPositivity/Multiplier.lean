module
public import SeriesPositivity.Basic

/-! # Clearing the geometric denominator -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

noncomputable section

def Z (b : ℚ) := term 1 b
def D (b : ℚ) : PS := 1 - Z b ^ 2
def N (b : ℚ) : PS := D b - Z b
def H (b : ℚ) : PS := PowerSeries.mk fun i ↦ if Even i then b^i else 0
def T (d : ℕ) (r : ℚ) := term d (e r d)

def plateau (r c : ℚ) (j : ℕ) : PS := PowerSeries.mk fun i ↦ c * e (3*r) (min i j)

def A (r b : ℚ) := N b ^ 3 * E (3*r)
def W (r b : ℚ) := N b ^ 2 * E (3*r)
def P (r b : ℚ) := D b * N b * E (2*r)

variable {r b c : ℚ} {j d : ℕ}

theorem Z_pow (b : ℚ) (n : ℕ) : Z b ^ n = term n (b^n) := by
  simp [Z, term, mul_pow]

theorem DH (b : ℚ) : D b * H b = 1 := by
  unfold D
  rw [sub_mul, one_mul, Z_pow]
  ext n
  rw [map_sub, coeff_term_mul, coeff_one]
  simp only [H, coeff_mk, Nat.even_iff]
  match n with
  | 0 | 1 => norm_num
  | n+2 =>
    rw [ite_eq_left (by omega : 2 ≤ n + 2), Nat.add_sub_cancel,
      show (n+2)%2 = n%2 by omega, pow_add]
    split_ifs <;> first | contradiction | omega | ring

theorem NH (b : ℚ) : N b * H b = 1 - Z b * H b := by rw [N, sub_mul, DH]

theorem ZH (b : ℚ) (n : ℕ) :
    coeff n (Z b * H b) = if Even n then 0 else b^n := by
  rw [Z, coeff_term_mul]
  simp only [H, coeff_mk, Nat.even_iff]
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_left (by omega : 1 ≤ n+1), Nat.add_sub_cancel, pow_succ]
    split_ifs <;> first | omega | ring

theorem majorant (hd : Even d) (hr : 0 < r) (hb : b = r / (d+1)) :
    Below (extremal d r) (E (-r) - T d r * (N b * H b)) := by
  have hb' : 0 < b := by rw [hb]; positivity
  have bound (i : ℕ) : e r (d+i) ≤ e r d * b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, e_succ, pow_succ, ← mul_assoc]
      calc
        _ ≤ e r (d+i) * b := by
          rw [hb, ← mul_div_assoc]
          gcongr
          · exact mul_nonneg (e_pos hr _).le hr.le
          · omega
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hb'.le
  intro n
  rw [extremal, coeff_mk, map_sub, coeff_E, T, coeff_term_mul, NH, map_sub, ZH, coeff_one]
  by_cases h : n < d
  · simp [h, Nat.not_le.mpr h]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [ite_eq_left (by omega : d ≤ d+i), Nat.add_sub_cancel_left, ite_eq_right h]
  have he : Even (d+i) ↔ Even i := by simp [Nat.even_add, hd]
  cases i with
  | zero => simp [e, hd.neg_pow]
  | succ i =>
    simp only [he, ite_eq_right (Nat.succ_ne_zero i)]
    by_cases hi : Even (i+1)
    · simp [hi, e, (he.mpr hi).neg_pow]
    have ho := Nat.not_even_iff_odd.mp (mt he.mp hi)
    have hneg : e (-r) (d+(i+1)) = -e r (d+(i+1)) := by rw [e, ho.neg_pow, neg_div, e]
    simp only [hi, and_false, ite_false, hneg]
    linarith [bound (i+1)]

theorem e_mono {a : ℚ} {l n : ℕ} (hl : l ≤ n) (hn : (n : ℚ) ≤ a) :
    e a l ≤ e a n := by
  induction n, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    push_cast at hn
    apply (ih (by linarith)).trans
    rw [e_succ, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hn (e_pos (by linarith [(Nat.cast_nonneg (α := ℚ) n)]) _).le

theorem conv_mono {f g : PS} (hf : Pos f) (hg : Pos g)
    (hm : Monotone fun n ↦ coeff n g) : Monotone fun n ↦ coeff n (f*g) := by
  intro n m h
  simp only [conv]
  refine le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (hm (Nat.sub_le_sub_right h i)) (hf i)) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun i _ _ ↦ mul_nonneg (hf i) (hg _))

theorem plateau_bound (hr : 0 < r) (hc : 0 ≤ c) (hj : (j : ℚ) ≤ 3*r) (n : ℕ) :
    c * e (4*r) (min n j) ≤ coeff n (E r * plateau r c j) := by
  have hm : Monotone fun i ↦ coeff i (plateau r c j) := by
    intro i k h
    simp only [plateau, coeff_mk]
    exact mul_le_mul_of_nonneg_left (e_mono (min_le_min_right _ h)
      (le_trans (by exact_mod_cast min_le_right k j) hj)) hc
  have hE : Pos (E r) := fun i ↦ by rw [coeff_E]; exact (e_pos hr i).le
  have hs : Pos (plateau r c j) := fun i ↦ by
    rw [plateau, coeff_mk]
    exact mul_nonneg hc (e_pos (by positivity) _).le
  apply le_trans _ (conv_mono hE hs hm (min_le_left n j))
  dsimp only
  rw [← coeff_E, show 4*r = r + 3*r by ring, ← E_mul, conv, conv, mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ ↦ ?_
  rw [plateau, coeff_mk, coeff_E, coeff_E, min_eq_left (by omega : min n j - i ≤ j)]
  ring

theorem H_bound {v : PS} (hv : Pos v) (hm : Monotone fun n ↦ coeff n v)
    (hb : 0 ≤ b) {q : ℚ} (hq : 0 ≤ q) (hbq : b + q*b^2 ≤ q) (n : ℕ) :
    (1-q) * coeff n v ≤ coeff n (N b * H b * v) ∧ coeff n v ≤ coeff n (H b * v) := by
  have he := congrArg (fun f : PS ↦ f * v) (DH b)
  simp only [D, sub_mul, one_mul, mul_assoc, Z_pow] at he
  have hp : Pos (H b * v) := by
    apply Pos.mul _ hv
    intro i
    rw [H, coeff_mk]
    split <;> positivity
  have step (k : ℕ) := congrArg (coeff k) he
  simp only [map_sub, coeff_term_mul] at step
  have bound (k : ℕ) : b * coeff k (H b * v) ≤ q * coeff k v := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk := step k
      split at hk
      next h =>
        have h1 := (ih (k-2) (by omega)).trans
          (mul_le_mul_of_nonneg_left (hm (Nat.sub_le k 2)) hq)
        rw [show coeff k (H b * v) = _ from sub_eq_iff_eq_add.mp hk]
        linarith [mul_le_mul_of_nonneg_right hbq (hv k),
          mul_le_mul_of_nonneg_left h1 (sq_nonneg b)]
      next =>
        rw [sub_zero] at hk
        rw [hk]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hq (sq_nonneg b)]) (hv k)
  constructor
  · rw [NH, sub_mul _ _ v, one_mul, map_sub, mul_assoc (Z b), Z, coeff_term_mul]
    split
    · linarith [(bound (n-1)).trans (mul_le_mul_of_nonneg_left (hm (Nat.sub_le n 1)) hq)]
    · linarith [mul_nonneg hq (hv n)]
  · have hn := step n
    split at hn
    · linarith [mul_nonneg (sq_nonneg b) (hp (n-2))]
    · linarith

def shift (d : ℕ) (r : ℚ) (a : ℕ → ℚ) (n : ℕ) :=
  if d ≤ n then e r d * a (n-d) else 0

def floorV (r c : ℚ) (j n : ℕ) := c * e (4*r) (min n j)

/-- Two coefficient inequalities after clearing the geometric denominator. -/
structure Bounds (d j : ℕ) (r b c q : ℚ) : Prop where
  first (n : ℕ) : c * e (3*r) (min n j) ≤ coeff n (A r b) +
    shift d r (fun k ↦ (1-q) * floorV r c j k) n
  second (n : ℕ) : 0 ≤ coeff n (P r b) +
    shift d r (fun k ↦ coeff k (W r b) + shift d r (floorV r c j) k) n

theorem shift_le (hr : 0 < r) {a a' : ℕ → ℚ} (h : ∀ i, a i ≤ a' i) (d n : ℕ) :
    shift d r a n ≤ shift d r a' n := by
  unfold shift
  split
  · exact mul_le_mul_of_nonneg_left (h _) (e_pos hr d).le
  · exact le_rfl

theorem coeff_T (f : PS) (n : ℕ) :
    coeff n (T d r * f) = shift d r (fun k ↦ coeff k f) n := coeff_term_mul ..

theorem E_pow (r : ℚ) : E (2*r) = E r ^ 2 ∧ E (3*r) = E r ^ 3 := by
  constructor
  · rw [sq, E_mul, two_mul]
  · rw [pow_succ, sq, E_mul, E_mul, show 3*r = r+r+r by ring]

theorem identity (r b : ℚ) (t s : PS) :
    (E (-r) - t * (N b * H b)) *
      (E r + t * ((H b)^2 * (P r b + t * (W r b + t * (H b * (E r * s)))))) =
    1 - t^3 * (H b)^3 * (A r b + t * (N b * H b * (E r * s)) - s) := by
  have he : E (-r) * E r = 1 := by rw [E_mul, neg_add_cancel, E_zero]
  rw [P, W, A, (E_pow r).1, (E_pow r).2]
  have aux (x y a u v : PS) (h : x*y = 1) (h' : u*v = 1) :
      (x - t * (a * v)) *
        (y + t * (v^2 * (u*a*y^2 + t * (a^2*y^3 + t * (v * (y*s)))))) =
      1 - t^3 * v^3 * (a^3*y^3 + t * (a*v*(y*s)) - s) := by
    have h1 : v^2 * (u*a*y^2 + t * (a^2*y^3 + t * (v * (y*s)))) =
        y * (a*v*y + t * (a^2*v^2*y^2 + t * (v^3*s))) := by
      linear_combination (a*v*y^2) * h'
    rw [h1]
    linear_combination (1 + t * (a*v*y + t * (a^2*v^2*y^2 + t * (v^3*s)))) * h
  exact aux _ _ _ _ _ he (DH b)

theorem Bounds.good {q : ℚ} (hd : Even d) (hd' : 0 < d)
    (hr : 0 < r) (hb : b = r / (d+1)) (hc : 0 ≤ c) (hj : (j : ℚ) ≤ 3*r)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hbq : b + q*b^2 ≤ q)
    (bounds : Bounds d j r b c q) : Good d := by
  let s := plateau r c j
  let v := E r * s
  have hE : Pos (E r) := fun i ↦ by rw [coeff_E]; exact (e_pos hr i).le
  have hs : Pos s := fun i ↦ by
    unfold s
    rw [plateau, coeff_mk]
    exact mul_nonneg hc (e_pos (by positivity) _).le
  have hm : Monotone fun i ↦ coeff i s := by
    intro i k h
    simp only [s, plateau, coeff_mk]
    exact mul_le_mul_of_nonneg_left (e_mono (min_le_min_right _ h)
      (le_trans (by exact_mod_cast min_le_right k j) hj)) hc
  have hb' : 0 ≤ b := by rw [hb]; positivity
  have hH : Pos (H b) := fun i ↦ by rw [H, coeff_mk]; split <;> positivity
  have hv := H_bound (hE.mul hs) (conv_mono hE hs hm) hb' hq hbq
  have hT : Pos (T d r) := Pos.term d (e_pos hr _).le
  have h₁ : Pos (A r b + T d r * (N b * H b * v) - s) := by
    intro n
    rw [map_sub, map_add, coeff_T, sub_nonneg]
    change coeff n (plateau r c j) ≤ _
    rw [plateau, coeff_mk]
    apply (bounds.first n).trans
    apply add_le_add le_rfl
    exact shift_le hr (fun k ↦ (mul_le_mul_of_nonneg_left (plateau_bound hr hc hj k)
      (sub_nonneg.mpr hq')).trans (hv k).1) _ _
  let w := P r b + T d r * (W r b + T d r * (H b * v))
  have h₂ : Pos w := by
    intro n
    unfold w
    rw [map_add, coeff_T]
    apply (bounds.second n).trans
    apply add_le_add le_rfl
    apply shift_le hr
    intro k
    rw [map_add, coeff_T]
    exact add_le_add le_rfl (shift_le hr
      (fun i ↦ (plateau_bound hr hc hj i).trans (hv i).2) _ _)
  refine ⟨r, hr, fun f u he hz hle ↦ multiplier he hz
    (fun n ↦ (hle n).trans (majorant hd hr hb n))
    (hE.add (hT.mul ((hH.pow 2).mul h₂))) ?_ ?_⟩
  · rw [map_add, coeff_E, T, coeff_term_mul, ite_eq_right (by omega : ¬d ≤ 0)]
    simp [e]
  · intro n
    unfold w v
    rw [identity, map_sub]
    exact sub_le_self _ (((hT.pow 3).mul (hH.pow 3)).mul h₁ n)
