module
import TamperedElephant

/-! # Independent type checks and dependency reports -/

open TamperedElephant MeasureTheory Finset Filter

#check (repaired : ∀ n : ℕ,
    keep 0 ∧ 0 ∉ nested n ∧ nested n ⊆ range n ∧ nested n ⊆ nested (n + 1) ∧
    range n \ nested n ⊆ range (n + 1) \ nested (n + 1) ∧
    (keep n → nested (n + 1) = nested n ∧
      range (n + 1) \ nested (n + 1) = insert n (range n \ nested n)) ∧
    (¬keep n → nested (n + 1) = insert n (nested n) ∧
      range (n + 1) \ nested (n + 1) = range n \ nested n))

#check (sparse_branch : ∀ b : Bool,
    Sparse (branch b))

#check (drift : ∀ t : ℕ,
    ((t : ℝ) ^ 3 - 1) / 4 ≤ ∫ w, S nested (time t) w ∂law half high)

#check (escape :
    Tendsto (fun t : ℕ ↦ (law half high).real
      {w | S nested (time t) w < ((t : ℝ) ^ 3 - 1) / 8}) atTop (nhds 0))

#check (raw : ∀ R : ℝ, 0 < R →
    Tendsto (fun t ↦ (law half high).real
      {w | S nested (time t) w < R * Real.sqrt (time t)}) atTop (nhds 0))

#check (separation : ∀ (a : ℕ → ℝ) (t : ℕ), 1 ≤ t →
    (1 - 512 / (t : ℝ) ^ 2) / 2 ≤ joint.real
      {z | (t : ℝ) ^ 3 / 16 ≤ |switched (time t) z - a (time t)|})

#check (centers : ∀ (a : ℕ → ℝ) (R : ℝ), 0 < R →
    1 / 2 ≤ liminf (fun t ↦ joint.real
      {z | R * Real.sqrt (time t) ≤ |switched (time t) z - a (time t)|}) atTop)

#check (proper :
    Sparse front ∧ ∀ n, 1 ≤ n → front n ⊂ range n)

#check (unbiased : ∀ n : ℕ,
    (∫ w, S front n w ∂law high half) = 0)

#check (critical : ∀ n : ℕ, 2 ≤ n →
    energy n ≤ 3 * scale n / Real.log n)

#check (collapse :
    Tendsto energy atTop (nhds 0))

#print axioms repaired
#print axioms sparse_branch
#print axioms drift
#print axioms escape
#print axioms raw
#print axioms separation
#print axioms centers
#print axioms proper
#print axioms unbiased
#print axioms critical
#print axioms collapse
