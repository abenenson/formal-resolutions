module
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential

/-! # Constant-rate dendrites

Left and right slots remain distinct at unary nodes. Rates are for accepted jumps.
See Nugent, Page and Andreae, Sections 2 and 5.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace DendriteTransience

/-- Nonempty finite trees with two labelled slots. -/
inductive Tree
  | tip
  | left (s : Tree)
  | right (t : Tree)
  | fork (s t : Tree)
  deriving DecidableEq, Countable

open DendriteTransience.Tree

instance : MeasurableSpace Tree := ⊤
instance : MeasurableSingletonClass Tree := ⟨fun _ ↦ trivial⟩

/-- Positive constant rates of growth, branching and retraction. -/
structure Rates where
  g : ℝ
  b : ℝ
  r : ℝ
  hg : 0 < g
  hb : 0 < b
  hr : 0 < r

/-- Strictly below the retraction threshold. -/
def Supercritical (p : Rates) : Prop := p.r < p.g + Real.sqrt (2 * p.b * p.g)

/-- Vertex count. -/
def nodes : Tree → ℕ
  | tip => 1
  | left s | right s => nodes s + 1
  | fork s t => nodes s + nodes t + 1

/-- Height in edges. -/
def ht : Tree → ℕ
  | tip => 0
  | left s | right s => ht s + 1
  | fork s t => max (ht s) (ht t) + 1

/-- Trees of height at most n. -/
def box : ℕ → Finset Tree
  | 0 => {tip}
  | n + 1 =>
    {tip} ∪ ((box n).image left ∪ ((box n).image right ∪
      ((box n) ×ˢ (box n)).image (fun u ↦ fork u.1 u.2)))

/-- Each unary vertex contributes x and each binary vertex contributes y. -/
def mass (p : Rates) : Tree → ℝ
  | tip => 1
  | left s | right s => (p.g / (2 * p.r)) * mass p s
  | fork s t => (p.g / (2 * p.r) * (p.b / p.r)) * mass p s * mass p t

/-- Off-diagonal rates, with zero on the diagonal. The recursive calls preserve
the other slot and never retract the subtree root. -/
def Q (p : Rates) : Tree → Tree → ℝ
  | tip, left s | tip, right s => if s = tip then p.g / 2 else 0
  | left s, tip | right s, tip => if s = tip then p.r else 0
  | left s, left t | right s, right t => Q p s t
  | left s, fork u v => if s = u ∧ v = tip then p.b else 0
  | right t, fork u v => if t = v ∧ u = tip then p.b else 0
  | fork u v, left s => if s = u ∧ v = tip then p.r else 0
  | fork u v, right t => if t = v ∧ u = tip then p.r else 0
  | fork s t, fork u v =>
    (if t = v then Q p s u else 0) + (if s = u then Q p t v else 0)
  | _, _ => 0

/-- Edge conductance. -/
def c (p : Rates) (s t : Tree) := mass p s * Q p s t

/-- Total jump intensity. -/
def rate (p : Rates) (s : Tree) := ∑ t ∈ box (ht s + 1), Q p s t

/-- Transition probability of the embedded chain. -/
def P (p : Rates) (s t : Tree) := Q p s t / rate p s

/-- Dirichlet energy on the induced network. -/
def energy (p : Rates) (A : Finset Tree) (f : Tree → ℝ) :=
  (∑ s ∈ A, ∑ t ∈ A, c p s t * (f s - f t) ^ 2) / 2

/-- The same constant works at every height and on all sufficiently large boxes. -/
def Dirichlet (p : Rates) (B : ℝ) : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, ∀ f : Tree → ℝ, (∀ s, n < ht s → f s = 0) →
    f tip ^ 2 ≤ 4 * B * energy p (box (n + K + 1)) f

/-- Every finite path cylinder, including its initial state. -/
def JumpLaw (p : Rates) (a : Tree) (μ : Measure (ℕ → Tree)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (u : ℕ → Tree) (n : ℕ),
    μ.real {w | ∀ i ≤ n, w i = u i} =
      if a = u 0 then ∏ i ∈ range n, P p (u i) (u (i + 1)) else 0

/-- The independent product of unit exponential clocks. -/
def clocks : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ expMeasure 1)

/-- Jump time after N holds on a state path and clock sequence. -/
def jumpTime (p : Rates) (N : ℕ) (z : (ℕ → Tree) × (ℕ → ℝ)) :=
  ∑ i ∈ range N, z.2 i / rate p (z.1 i)

/-- Joint law of the chain and independent clocks, with a quantitative lifetime bound. -/
def Conservative (p : Rates) (a : Tree) (μ : Measure (ℕ → Tree)) : Prop :=
  IsProbabilityMeasure (μ.prod clocks) ∧
  (∀ N : ℕ, ∀ t : ℝ, 0 ≤ t →
    (μ.prod clocks).real {z | jumpTime p N z ≤ t} ≤
      Real.exp ((p.g + p.b + p.r) * t) * nodes a / ((nodes a : ℝ) + N)) ∧
  ∀ᵐ z ∂μ.prod clocks, StrictMono (fun n ↦ jumpTime p n z) ∧
    Tendsto (fun n ↦ jumpTime p n z) atTop atTop

/-- A uniform quantitative escape bound at the singleton and simultaneous transience
from every finite initial state. The first return can only occur after departure. -/
def Transience (p : Rates) : Prop :=
  ∃ B : ℝ, 0 < B ∧ Dirichlet p B ∧ 0 < 1 / (4 * B * p.g) ∧
    ∀ a : Tree, ∃ μ : Measure (ℕ → Tree), JumpLaw p a μ ∧ Conservative p a μ ∧
      (a = tip → 1 / (4 * B * p.g) ≤ μ.real {w | ∀ n : ℕ, w (n + 1) ≠ tip}) ∧
      (∀ᵐ w ∂μ, ∀ d : Tree, {n | w n = d}.Finite)
