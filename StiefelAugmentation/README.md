# One extra row can shorten a Stiefel path

For **every p < n < 2p**, there exist two joined orthonormal p-frames in ℝⁿ
that become strictly closer when one zero row is appended. The same pair works
on an interval ending at β = 1, which disproves Conjecture 6.2.
The smallest example takes **(e₁, e₂) to (e₃, −e₂)**.
After appending the zero row, the first column can turn toward e₃ while the
second turns through e₄ in four dimensions.

| Question | Lean results | Provenance |
| --- | --- | --- |
| [Mataigne, Absil and Miolane, arXiv:2408.07072v1, pp. 15–16](https://arxiv.org/pdf/2408.07072v1#page=15) | [General shortcut, 3 × 2 example and negation](Results.lean) | Self-contained Mathlib formalization of source paper |

## Which distance?

[Equations (2.1)–(2.3)](https://arxiv.org/pdf/2408.07072v1#page=3) take the infimum
of integrated speeds along C¹ frame curves. At β = 1 the speed is the Frobenius norm
of the velocity matrix. [The definitions](Basic.lean) use column derivatives on
[0, 1]. [The matrix comparison](MatrixLength.lean) proves agreement with the trace
formula and the ambient matrix path integral. The proof uses the paper’s C¹ class
directly. It neither imports PaperLib’s TauCeti-dependent `Manifold.riemannianEDist`
nor establishes a formal equivalence to that definition.

## Why the shortcut is strict at β = 1

Put m = n − p. Start with the first p coordinate axes. Turn column j for j = 1, …, m
through a right angle toward axis p + j, reverse column m + 1 and
leave the rest fixed. A [moving normal](Rotations.lean) in the first rotation plane
gives an original joining curve. After padding, the new axis supplies a fixed normal
for the half turn. The [simultaneous turns](Shortcut.lean#L143) have length **π√(1 + m/4)**.

Every curve has length at least the Euclidean norm of its column angles, by
[the spherical bound](Sphere.lean) and [Cauchy–Schwarz](Product.lean). If the original
infimum were this small, [compactness and equality in a sum of squares](Rigidity.lean)
would give two intermediate frames trisecting every column angle. The two intermediate
positions of the reversing column would sum to a [nonzero vector perpendicular
to both endpoint frames](Obstruction.lean). Together those frames use every axis.
This proves [strictness and the exact padded distance](Shortcut.lean).

## How far the comparison extends

Fix these two frames. Write **a** for their distance after padding and **b** for
their original distance, both at β = 1. The construction gives 0 < a < b.
The [interval theorem](Interval.lean) proves strict shortening for the same
frames whenever **(a/b)² < β ≤ 1**. Since (a/b)² lies strictly between zero
and one, this interval has nonempty interior. The threshold depends on the
pair. The theorem leaves the lower endpoint and smaller parameters undecided.

For 0 < β ≤ 1, Bessel’s inequality bounds the squared norm of each velocity
column’s projection onto the frame by the squared norm of that column.
In (2.1) this gives √β times the speed at one as a lower bound for the
speed at β, with the speed at one as an upper bound. Integrating the
continuous speeds gives the same bounds for each curve’s length.

The admissible C¹ curves do not depend on β. The construction supplies a
curve in each dimension, and all lengths are nonnegative, so both sets of
lengths are nonempty and bounded below. Taking infima gives a padded distance at most a
and an original distance at least √β b. The interval condition gives a < √β b.

## Verify

Run `bash scripts/check.sh --wfail` from the repository root. The [concrete check](../scripts/stiefel-augmentation/Witness.lean)
tests both paths and the exact padded distance. [`curve_witness`](Results.lean)
gives an original C¹ curve and a positive minimizing padded curve at β = 1
for every such pair of dimensions. The witness also checks that the interval
contains one and has nonempty interior.

The [Apache 2.0 license](../LICENSE) covers the retained PaperLib definitions
[`zeroPadMatrix`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Riemannian/StiefelRowAugmentation.lean#L49-L51),
[`betaAmbientBilin`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Riemannian/StiefelBetaMetric.lean#L737-L745)
and [`betaCurveLength`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Riemannian/StiefelBetaMetric.lean#L1181-L1183).
The [PaperLib conjecture](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Riemannian/StiefelRowAugmentation.lean#L206-L213)
uses the same joined-frame condition.
