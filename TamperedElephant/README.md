# Sparse tampering can change the elephant walk’s scale

| Question | Formal statements | Provenance |
| --- | --- | --- |
| [Mulay, Sahasrabudhe and Thacker, Problem 1.13, arXiv:2607.28614v1](https://arxiv.org/pdf/2607.28614v1#page=8) | [Three counterexamples](Results.lean) | Self-contained Mathlib formalization of source paper |

Does tampering with a vanishing fraction of memory preserve classical scaling?
The word “qualitatively” leaves centering and the limit law open. We test the
raw scales in [Theorem 1.7](https://arxiv.org/pdf/2607.28614v1#page=6) and
also allow arbitrary deterministic centering below criticality.

[The walk](Basic.lean) starts with a fair sign. At time n a uniform index
selects one of the first n steps. A hit on Dₙ gives a fresh sign with plus
probability λ. Otherwise the walk copies the selected step with probability p
and reverses it with probability 1 − p. Independent rows drive the recursion.
We apply [equations (1.3)–(1.4)](https://arxiv.org/pdf/2607.28614v1#page=3)
also at n = 1 to specify the missing second step. Lean index i denotes site i + 1.

**A · Raw position.** Take p = 1/2, λ = 3/4. Keep site 1. Tamper permanently
with each site j ≥ 2 where ⌊j^(3/4)⌋ increases. Both sets grow by inclusion,
as in Definitions 1.1–1.2. The [count](Schedule.lean) is ⌊n^(3/4)⌋ − 1.
The [conditional drift](Drift.lean) is that count divided by 2n, and
the variance is at most n. At n = 2t⁴ and t ≥ 2, the mean is at least
[t³/4](Below.lean#L44-L62). The estimate includes the drift of at least 1/4
already accumulated by time 8.
The probability of falling below (t³ − 1)/8 tends to zero. Thus Sₙ/√n
escapes every bounded interval along these times.

**B · Joint law.** Keep A’s parameters and times n = 2t⁴. One fair coin
selects A or no tampering forever. The coin is independent of the drivers.
The resulting positions depend on it.
Both schedules have density zero. The untampered branch has mean zero.
By A the two means differ by at least t³/4 for t ≥ 2, so at least one
lies at distance t³/8 or more from any deterministic center aₙ.
[Chebyshev’s inequality](Mixture.lean)
gives probability at least (1 − 512/t²)/2 of distance at least t³/16.
At every radius R√n with R > 0 the tail has lower limit at least 1/2.
Both failures of [tightness](Tightness.lean) hold for the marginal laws.

**C · Critical scale.** Take p = 3/4, λ = 1/2. Start with empty masks for n < 4,
then tamper with the first ⌈n/√(1 + log n)⌉ sites. These prefixes grow by
inclusion, but the untampered sets do not. For example, site 1 is untampered
at n = 3 and tampered at n = 4. Thus C uses the general masks in equations
(1.3)–(1.4). Definitions 1.1–1.2 require both sets to grow by inclusion.
[Sign reversal](Symmetry.lean) gives zero mean.
[Positive pair correlations](Correlation.lean) bound the contribution removed
by the prefix. [Telescoping](Envelope.lean) bounds the mean square of
Sₙ/√(n log n) by 3√(1 + log n)/log n for n ≥ 2. This tends to zero,
so the laws converge to δ₀, excluding the classical N(0,1) limit.

Shiozawa (2022) already covers A’s growth in
[Example 3.6, p. 8](https://arxiv.org/pdf/2206.12595v2#page=8) and its centered
Gaussian fluctuations in [Example 4.13, p. 19](https://arxiv.org/pdf/2206.12595v2#page=19).
Set αₙ = 0 and εₙ = card(Dₙ)/(2n) in his transition law.
Shiozawa and [Fan and Qi (2026), Example 2.4](https://arxiv.org/pdf/2610.16065#page=10)
give altered critical scales with time-dependent reinforcement. Here a fixed
prefix removes a sum of past signs that depends on their order.
These examples leave open other qualitative phase boundaries and fluctuation
questions conditional on a schedule. Theorem 1.7 imposes stronger rates
that these examples fail. We draw no conclusion about the
supercritical case or the renewal model of Problem 1.14.

## Verify

From the repository root, run `bash scripts/check.sh --wfail`.
The [consumer](../scripts/tampered-elephant/Consumer.lean) checks the types of
the three scaling counterexamples. The script also audits axiom dependencies
and runs the [negative controls](../scripts/tampered-elephant/mutations.py).
