module
public import DendriteTransience.Escape
public import DendriteTransience.Clocks

/-! # Supercritical dendrite transience -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace DendriteTransience
open DendriteTransience.Tree

/-- From every finite start, all positive rates give a jump law with infinite lifetime. -/
theorem jump_process (p : Rates) (a : Tree) :
    ∃ μ : Measure (ℕ → Tree), JumpLaw p a μ ∧ Conservative p a μ :=
  ⟨law p a, cylinders p a, conservative p a⟩

/-- Positive escape and almost sure transience throughout the supercritical regime. -/
theorem supercritical (p : Rates) (h : Supercritical p) : Transience p := by
  obtain ⟨B, hB, hd⟩ := dirichlet p h
  have hg := p.hg
  refine ⟨B, hB, hd, by positivity, fun a ↦ ⟨law p a, cylinders p a, conservative p a,
    ?_, visits_finite p a B hB hd⟩⟩
  rintro rfl
  exact escape p B hB hd

/-- The strict white region in Figure 11 of Nugent, Page and Andreae, restoring g. -/
theorem white_region (p : Rates) (_hb : 2 * p.g < p.b) (_hr : 3 * p.g < p.r)
    (h : p.r < p.g + Real.sqrt (2 * p.b * p.g)) : Transience p := supercritical p h

/-- The additional line r = 3g above the branching cutoff. -/
theorem boundary (p : Rates) (hb : 2 * p.g < p.b) (hr : p.r = 3 * p.g) :
    Transience p := by
  apply supercritical
  unfold Supercritical
  have hg := p.hg
  have hp := p.hb
  nlinarith [Real.sqrt_nonneg (2 * p.b * p.g),
    Real.sq_sqrt (show 0 ≤ 2 * p.b * p.g by positivity), mul_lt_mul_of_pos_right hb hg]
