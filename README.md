# Formal Resolutions

[![Lean CI](https://github.com/abenenson/formal-resolutions/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/formal-resolutions/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/formal-resolutions)](https://github.com/abenenson/formal-resolutions/releases)

**Six Lean 4 proofs and counterexamples connect questions from the research literature to precise, machine-checked statements.**

Each entry explains the key step of the proof and which parts of the original question it settles.

| Question | Answer | Formal statement | Provenance |
| --- | --- | --- | --- |
| [Carneiro and Weigt, Conjecture 1.1](https://arxiv.org/pdf/2610.18544v1#page=2) | [Maximal convolution can increase variation](MaximalVariation/README.md) | [Three theorems](MaximalVariation/Results.lean) | Exact upstream Lean header |
| [Mataigne, Absil and Miolane, Conjecture 6.2](https://arxiv.org/pdf/2408.07072v1#page=16) | [One zero row can shorten intrinsic distance](StiefelAugmentation/README.md) | [General shortcut and negation](StiefelAugmentation/Results.lean) | Self-contained Mathlib formalization of source paper |
| [Senen–Cerda, Conjecture 5](https://arxiv.org/pdf/2412.12413v1#page=19) | [Restricting measurements costs at most a factor of two](SubspaceMeasurement/README.md) | [Comparison and ratio bounds](SubspaceMeasurement/Results.lean) | Self-contained Mathlib formalization of source paper |
| [Nugent, Page and Andreae, §8, Figure 11](https://arxiv.org/pdf/2612.18738v1#page=30) | [Supercritical dendrite transience](DendriteTransience/README.md) | [Jump chain and non-explosion](DendriteTransience/Results.lean) | Self-contained Mathlib formalization of source paper |
| [Mulay, Sahasrabudhe and Thacker, Problem 1.13](https://arxiv.org/pdf/2607.28614v1#page=8) | [Sparse tampering can change the elephant walk’s scale](TamperedElephant/README.md) | [Raw, joint-law and critical limits](TamperedElephant/Results.lean) | Self-contained Mathlib formalization of source paper |
| [Engbers, Galvin and Smyth, Conjecture 1.7](https://ajc.maths.uq.edu.au/pdf/89/ajc_v89_p061.pdf#page=6) | [An even first gap gives a nonnegative reciprocal](SeriesPositivity/README.md) | [Rational series theorem](SeriesPositivity.lean#L20) | Exact upstream Lean header |

The exact headers are the conjectures addressed by `MaximalVariation.refutation`
and `Combinatorics.thinnedExpReciprocal`. The near-box and smooth counterexamples
are local strengthenings. The real exponential generating function theorem
`Combinatorics.egsCoefficients` is a local formulation of the series result.

The Stiefel entry formalizes [Eqs. (2.1)–(2.3)](https://arxiv.org/pdf/2408.07072v1#page=3)
and Conjecture 6.2 directly in Mathlib. At β = 1 the distance is the infimum of integrated
Frobenius speeds along C¹ curves. The entry does not import PaperLib’s TauCeti-dependent
`Manifold.riemannianEDist` header or prove equivalence to it.

The subspace measurement entry follows [Eqs. (10)–(13)](https://arxiv.org/pdf/2412.12413v1#page=4).
It represents complex subspaces by isometries and complete rank-one projective
measurements by unitary bases. It does not import PaperLib’s TauCeti-dependent
predicate or prove equivalence to it.

The dendrite entry follows [§§2–2.2](https://arxiv.org/pdf/2612.18738v1#page=3)
with a protected root and labelled child slots. It does not construct a
càdlàg Markov process at deterministic times.

## Check a result

- **Maximal variation.** A mixture of two centered boxes disproves the general
  assertion for radially nonincreasing kernels. Lean proves a strict variation gap
  for every representative of the output. The distributional conclusion uses
  the one-dimensional BV representative theorem outside Lean. The centered
  single-box case remains open.
- **Stiefel distance.** For every p < n < 2p, fix the pair of frames from the
  [shortcut construction](StiefelAugmentation/README.md). Let a and b be their
  padded and original distances at β = 1. Then 0 < a < b, and adding one zero
  row strictly shortens the distance for [every (a/b)² < β ≤ 1](StiefelAugmentation/Interval.lean).
- **Subspace measurement.** The factor-two comparison holds for mixed states.
  For 1 ≤ r ≤ n, the subspace optimum is positive and the worst ratio is at most
  2 − 2/(r² + 1). Whether a uniform factor of one suffices remains open.
- **Dendrite transience.** Let r, g and b denote the positive constant rates
  of leaf retraction, growth at a leaf and addition of a missing sibling.
  When r < g + √(2bg), the embedded chain almost surely visits each tree
  only finitely often from every finite start. The independent exponential clocks
  rule out explosion.
- **Tampered elephant walks.** In Example A, sparse tampering drives the raw
  position beyond the √n scale along a subsequence, a growth effect already
  covered by Shiozawa (2022). In Example B, one fair coin chooses A’s schedule
  or no tampering for the entire walk. No deterministic centering makes the
  √n-scaled marginals tight under the joint law. At criticality, Example C
  converges in law to zero on the √(n log n) scale. It uses the general masks
  of equations (1.3)–(1.4) because it fails the nesting condition in Definitions
  1.1–1.2. Other interpretations of Problem 1.13 remain open.
- **Thinned exponential series.** Thin the alternating series for exp(−x).
  Keep the constant term, odd degrees in A with 1 in A, and positive even
  degrees in B. If the first missing degree is even, the reciprocal has
  nonnegative coefficients for every choice of later terms.

## Use the collection

For a Lean 4.36.0 project beside this checkout, add the following dependency
to your `lakefile.toml`. Use the same [Mathlib revision](lakefile.toml) in both projects.

```toml
[[require]]
name = "formal-resolutions"
path = "../formal-resolutions"
```

Then import the collection and inspect the results.

```lean
import FormalResolutions

#check MaximalVariation.refutation
#check MaximalVariation.exists_counterexample_close_to_box
#check MaximalVariation.exists_essential_and_smooth_counterexample
#check MaximalVariation.twoBox_gap
#check StiefelAugmentation.shortcut_of_intermediate
#check StiefelAugmentation.shortcut_interval
#check StiefelAugmentation.not_rowAugmentationConjecture
#check SubspaceMeasurement.optimum_add_overlap_le
#check SubspaceMeasurement.ratio_le_rank
#check SubspaceMeasurement.conjecture_five
#check DendriteTransience.supercritical
#check DendriteTransience.white_region
#check DendriteTransience.boundary
#check DendriteTransience.jump_process
#check TamperedElephant.raw
#check TamperedElephant.centers
#check TamperedElephant.point_mass
#check Combinatorics.thinnedExpReciprocal
#check Combinatorics.egsCoefficients
```

With the toolchain and Mathlib revision pinned in this repository, run
`bash scripts/check.sh --wfail` at the root. The checks build the library,
test the stated types, inspect axiom dependencies and reject altered claims.
Each entry explains its hypotheses, gives a proof sketch and cites its sources.

The [license](LICENSE) is Apache 2.0. The Stiefel entry retains the zero-padding
and matrix integral formulas with attribution. The [MaximalVariation interface](MaximalVariation.lean)
abbreviates five PaperLib definitions. Its conjecture is definitionally equal to
the original. The series entry retains three [PowerSeries definitions](SeriesPositivity/Basic.lean)
and the [rational conjecture](SeriesPositivity/Bridge.lean#L23-L31). Compile separately from
PaperLib because the compatibility declarations keep their original names in
`PaperLib.MeasureTheory`, `PowerSeries` and `Combinatorics`.

## Cite the collection

Cite [Formal Resolutions v1.0.0](https://doi.org/10.5281/zenodo.25537717) for the proofs in this release.
Use the [DOI for all versions](https://doi.org/10.5281/zenodo.25537716) to cite the collection as a whole.
