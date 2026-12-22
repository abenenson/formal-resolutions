module
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-!
# Tampered memory elephant walks

Mulay, Sahasrabudhe and Thacker, arXiv 2607.28614v1, §1.1. Site i in Lean
means site i + 1 in the paper. Row zero supplies the initial sign.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace TamperedElephant

/-- History index, copy coin and innovation coin. The first two fields at zero are unused. -/
abbrev Row (n : ℕ) := (Fin (n.pred + 1) × Bool) × Bool

/-- One independent row per increment. -/
abbrev Ω := ∀ n, Row n

/-- A mask at time n is a subset of range n. -/
abbrev Mask := ℕ → Finset ℕ

/-- Fair plus probability. -/
def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Biased plus probability. -/
def high : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

/-- Product law within a row. The last coin at zero is X₁. -/
def row (p l : unitInterval) (n : ℕ) : Measure (Row n) :=
  ((uniformOn Set.univ).prod (bernoulliMeasure true false p)).prod
    (bernoulliMeasure true false (if n = 0 then half else l))

instance (p l : unitInterval) (n : ℕ) : IsProbabilityMeasure (row p l n) := by
  unfold row
  infer_instance

/-- Law of the entire driving sequence. -/
def law (p l : unitInterval) : Measure Ω := Measure.infinitePi (row p l)

/-- Independent fair schedule choice made once for the whole walk. -/
def joint : Measure (Bool × Ω) := (bernoulliMeasure true false half).prod (law half high)

/-- Convert a plus event into a sign. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Increment at site i + 1. The usual sampling rule applies even to the second step. -/
def X (D : Mask) (w : Ω) : ℕ → ℝ
  | 0 => sign (w 0).2
  | n + 1 =>
    if (w (n + 1)).1.1.val ∈ D (n + 1) then sign (w (n + 1)).2
    else sign (w (n + 1)).1.2 * X D w (w (n + 1)).1.1.val
termination_by i => i
decreasing_by exact (w (n + 1)).1.1.isLt

/-- Raw position after n increments. -/
def S (D : Mask) (n : ℕ) (w : Ω) : ℝ := ∑ i ∈ range n, X D w i

/-- Integer count before deleting the first site. -/
def countAt (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊

/-- The retention chain L, indexed starting at zero. -/
def keep (i : ℕ) : Prop := i = 0 ∨ countAt (i + 1) ≤ countAt i

open scoped Classical in
/-- Give each site its permanent label on arrival. -/
def nested (n : ℕ) := (range n).filter fun i ↦ ¬keep i

/-- Select the whole schedule exogenously. -/
def branch (b : Bool) : Mask := if b then nested else fun _ ↦ ∅

/-- Position under the joint law. -/
def switched (n : ℕ) (z : Bool × Ω) := S (branch z.1) n z.2

/-- Observation times for both subcritical examples. -/
def time (t : ℕ) := 2 * t ^ 4

/-- Slowly growing critical envelope. -/
def scale (n : ℕ) := Real.sqrt (1 + Real.log n)

/-- Prefix length with a proper start. -/
def depth (n : ℕ) : ℕ := if n < 4 then 0 else ⌈(n : ℝ) / scale n⌉₊

/-- Deterministic critical schedule. -/
def front (n : ℕ) := range (depth n)

/-- Trivial size in the terminology of (1.12). -/
def Sparse (D : Mask) : Prop :=
  Tendsto (fun n ↦ ((D n).card : ℝ) / n) atTop (nhds 0)

/-- Mean square in the classical critical normalization. -/
def energy (n : ℕ) :=
  ∫ w, (S front n w / Real.sqrt (n * Real.log n)) ^ 2 ∂law high half

instance (p l : unitInterval) : IsProbabilityMeasure (law p l) := by
  unfold law
  infer_instance

instance : IsProbabilityMeasure joint := by
  unfold joint
  infer_instance

@[simp] lemma square_sign (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

lemma square_X (D : Mask) (w : Ω) (n : ℕ) : X D w n ^ 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [X]
    | succ n =>
      rw [X]
      split
      · exact square_sign _
      · rw [mul_pow, square_sign, one_mul]
        exact ih _ (w (n + 1)).1.1.isLt

lemma S_succ (D : Mask) (n : ℕ) (w : Ω) :
    S D (n + 1) w = S D n w + X D w n := sum_range_succ _ _

end TamperedElephant
