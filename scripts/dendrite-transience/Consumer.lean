module
import DendriteTransience

/-! # Public dendrite contracts and proof dependencies -/

open MeasureTheory Filter
namespace DendriteTransience
open DendriteTransience.Tree

#check (balance : ∀ (p : Rates) (s t : Tree), c p s t = c p t s ∧
    (Q p s t ≠ 0 → c p s t = p.r * mass p (if nodes s < nodes t then t else s)))

#check (rate_bounds : ∀ (p : Rates) (s : Tree),
    0 < rate p s ∧ rate p s ≤ (p.g + p.b + p.r) * nodes s)

#check (jump_process : ∀ (p : Rates) (a : Tree), ∃ μ : Measure (ℕ → Tree),
    JumpLaw p a μ ∧ IsProbabilityMeasure (μ.prod clocks) ∧
    (∀ N : ℕ, ∀ t : ℝ, 0 ≤ t →
      (μ.prod clocks).real {z | jumpTime p N z ≤ t} ≤
        Real.exp ((p.g + p.b + p.r) * t) * nodes a / ((nodes a : ℝ) + N)) ∧
    ∀ᵐ z ∂μ.prod clocks, StrictMono (fun n ↦ jumpTime p n z) ∧
      Tendsto (fun n ↦ jumpTime p n z) atTop atTop)

#check (supercritical : ∀ (p : Rates), p.r < p.g + Real.sqrt (2 * p.b * p.g) →
    ∃ B : ℝ, 0 < B ∧ Dirichlet p B ∧ 0 < 1 / (4 * B * p.g) ∧
      ∀ a : Tree, ∃ μ : Measure (ℕ → Tree), JumpLaw p a μ ∧ Conservative p a μ ∧
        (a = tip → 1 / (4 * B * p.g) ≤ μ.real {w | ∀ n : ℕ, w (n + 1) ≠ tip}) ∧
        (∀ᵐ w ∂μ, ∀ d : Tree, {n | w n = d}.Finite))

#check (white_region : ∀ (p : Rates), 2 * p.g < p.b → 3 * p.g < p.r →
    p.r < p.g + Real.sqrt (2 * p.b * p.g) → Transience p)

#check (boundary : ∀ (p : Rates), 2 * p.g < p.b → p.r = 3 * p.g → Transience p)

#print axioms DendriteTransience.balance
#print axioms DendriteTransience.rate_bounds
#print axioms DendriteTransience.jump_process
#print axioms DendriteTransience.supercritical
#print axioms DendriteTransience.white_region
#print axioms DendriteTransience.boundary
