# Maximal convolution can increase variation on the line

| Question | Lean result | Provenance |
| --- | --- | --- |
| [Carneiro and Weigt, Conjecture 1.1](https://arxiv.org/pdf/2610.18544v1#page=2) | [Negation of the conjecture](Results.lean#L49) | Exact upstream Lean header |

The near-box and smooth counterexamples are two local strengthenings.

[Carneiro and Weigt’s Conjecture 1.1](https://arxiv.org/pdf/2610.18544v1#page=2)
asks whether maximal convolution with any radially nonincreasing probability
density on the line preserves the input’s total variation as an upper bound.
A mixture of two centered boxes disproves this for functions of bounded variation.
For **every** radius ratio $L\gt 1$ and tolerance $\varepsilon\gt 0$, an even, radially
nonincreasing probability density within $\varepsilon$ of the unit box in $L^1$
increases variation under maximal convolution. The same input works for a
Gaussian smoothing of the mixture that stays within the tolerance and is
smooth and strictly decreasing on $[0,\infty)$.

## The counterexample

Let $U_R$ be the uniform density on $[-R,R]$ and $B_t$ the centered average of
radius $t$. Put $\gamma=1-1/L$, choose $0\lt h\le\gamma/64$ sufficiently small,
and set $q=3h/(4\gamma)$. The mixture $K=(1-q)U_1+qU_L$ uses **one dilation**.

$$
M_K f(x)=\sup_{t>0}\big[(1-q)B_t |f|(x)+qB_{Lt}|f|(x)\big].
$$

Take $f=1$ on $|x|\le 1-h$, $f=2$ on $1-h\lt |x|\le1$, and zero elsewhere.
The narrow box collects both raised edges at the center. A little off center,
reaching even one edge forces the wide box to average over empty space.
Small radii preserve the peaks. Seven samples give a
[common lower bound](Transfer.lean) of $6+67h/200\gt 6+h/3$
for every a.e. representative of either output. The input variation is exactly six.
The [one-dimensional BV representative theorem](https://arxiv.org/pdf/2610.18544v1#page=31)
then gives the distributional conclusion outside Lean.

For a [concrete instance](../scripts/maximal-variation/Witness.lean), take
$L=2$, $h=1/128$ and $q=3/256$. The mixture lies within $1/32$ of the unit
box in $L^1$. The input has variation six, and every representative of the
maximal output has variation strictly greater than $6+1/384$.

## Scope and credit

[Carneiro, §4, Question 6](https://arxiv.org/pdf/1912.04625#page=8) asks which
kernels admit constant one. [s66lem’s public submission, Theorem 3](https://github.com/Okidoki9903/unsolved-science/pull/3604)
reports counterexamples with off-center bumps admitting a decreasing majorant.
Those kernels vanish near zero. Here the **kernels themselves** are radially decreasing.
The result makes no claim about the single box, pure Gaussian or Poisson kernels,
indicators, log-concave densities or larger constants.

## Verify

[Three theorem statements](Results.lean) · [Definitions](Basic.lean) · [Consumer](../scripts/maximal-variation/Consumer.lean)

Import `MaximalVariation` for the [collection interface](../MaximalVariation.lean).
Its five upstream definitions and six local definitions are Lean abbreviations.
The consumer uses `rfl` to check definitional equality with the local copy of
`PaperLib.MeasureTheory` in [Basic.lean](Basic.lean), including the operators’
implicit arguments. It does not import an external PaperLib package. Thus
`MaximalVariation.refutation` applies directly to the original conjecture.
The two existence theorems are aliases with unchanged types.
`MaximalVariation.twoBox_gap` gives the strict bound for the fixed mixture above.

From the root run `scripts/check.sh --wfail` with Lean 4.36.0 and the pinned
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
It checks the build, exact types, axiom dependencies and negative controls.
Set `STATEMENT_LINT` to a compatible external statement linter for strict diagnostics.

Five definitions retain the PaperLib contributors’ names and [Apache 2.0 license](../LICENSE).
Sources are [Basic](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/HarmonicAnalysis/ConvMaximal/Basic.lean)
and [LayerCake](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/HarmonicAnalysis/ConvMaximal/LayerCake.lean#L868-L871).
The proofs are independent. Compile separately from PaperLib to avoid name collisions.
