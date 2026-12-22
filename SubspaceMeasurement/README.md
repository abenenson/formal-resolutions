# Restricting a projective measurement costs at most a factor of two

| Question | Answer | Provenance |
| --- | --- | --- |
| [Albert Senen–Cerda, Conjecture 5](https://arxiv.org/pdf/2412.12413v1#page=19) | [Yes, with C = 2](Results.lean#L178) | Self-contained Mathlib formalization of source paper |

Let ρ and τ be any two density matrices supported on a common r-dimensional
subspace of a complex n-dimensional space, with 1 ≤ r ≤ n. A complete rank-one
projective measurement scores the overlap of τ with the state obtained by
measuring ρ and forgetting the outcome. Write A for the best ambient score,
B for the best score within the subspace and T for Re Tr(τρ).

**[A + T ≤ 2B](Results.lean#L82).** Both [maxima are attained](Results.lean#L35)
and [B is positive](Results.lean#L137), even when T vanishes. The worst ratio A/B
satisfies **[K ≤ 2 − 2/(r² + 1)](Results.lean#L195)**. This removes the dependence
on log⁴ r in [Theorem 1, equations (20)–(21)](https://arxiv.org/pdf/2412.12413v1#page=5).
The proof leaves the stronger question C = 1 undecided.

## Why signing works

For an isometric inclusion V, [compress](Results.lean#L61) the ambient projectors
to positive effects Eᵢ = VᴴPᵢV summing to I. By [equation (34)](https://arxiv.org/pdf/2412.12413v1#page=8)
the score is Σᵢ Q(Eᵢ), where Q(H) = Re Tr(τHρH). Each effect occurs twice.

[Choose signs](Signing.lean) one at a time. The average of Q(H + E) and Q(H − E)
is Q(H) + Q(E), so the better sign builds a Hermitian contraction scoring at least
the original sum. [Round](Rounding.lean) each eigenvalue to ±1 in the direction
favored by the first derivative. The quadratic remainder is nonnegative.

For the resulting reflection R, the two spectral blocks give the pinched state
(ρ + RρR)/2. [Diagonalize this state and R together](Refinement.lean).
Measuring ρ in that basis gives exactly the pinched state, scoring
(T + Q(R))/2. The basis can depend on ρ.

For the sharper bound, [vary the effect weights](Reduction.lean) along real linear
dependencies until at most r² remain. [Pairing effects with opposite signs](Pairing.lean)
improves the signing estimate by averaging over the choice of the first pair.

## Formal scope

The [definitions](Basic.lean) follow [arXiv:2412.12413v1, equations (10)–(13)](https://arxiv.org/pdf/2412.12413v1#page=4).
[Lean checks](Bases.lean) that unitary columns give exactly the required measurement
families and that lifting captures every state supported on the range of V.
This entry does not import the TauCeti-dependent [PaperLib predicate](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/QuantumInformation/SubspaceSuboptimality.lean#L1395-L1396).
No formal equivalence with that predicate is claimed.

## Verify

From the repository root, run `bash scripts/check.sh --wfail`.
The [consumer](../scripts/subspace-measurement/Consumer.lean) checks the types of
the measurement comparison and ratio bounds. The script also audits axiom dependencies
and runs the [negative controls](../scripts/subspace-measurement/mutations.py).
