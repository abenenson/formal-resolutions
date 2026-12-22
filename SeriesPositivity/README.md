# Nonnegative reciprocals of thinned exponential series

| Question | Lean result | Provenance |
| --- | --- | --- |
| [Engbers, Galvin and Smyth, Conjecture 1.7](https://ajc.maths.uq.edu.au/pdf/89/ajc_v89_p061.pdf#page=6) | [Rational power series theorem](../SeriesPositivity.lean#L20-L27) | Exact upstream Lean header |

Let $A$ be a set of positive odd integers containing $1$ and $B$ a set of
positive even integers. Define the coefficients $c_n$ by the formal identity

$$
\left(1-\sum_{a\in A}\frac{x^a}{a!}+\sum_{b\in B}\frac{x^b}{b!}\right)^{-1}
=\sum_{n\ge 0}c_n\frac{x^n}{n!}.
$$

If the least positive integer outside $A\cup B$ is $2m$ for some $m\ge 1$,
then **$c_0=1$ and $c_n\ge 0$ for every $n$**. Membership above the gap is
unrestricted within the two parity classes. Both sets may be infinite.

## Statements

- `Combinatorics.thinnedExpReciprocal` proves the
  [rational conjecture](Bridge.lean#L23-L31) with the [PaperLib header](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Analytic/ThinnedExp.lean#L510-L518).
  It asserts nonnegativity of every ordinary coefficient of the inverse over ℚ.
- [`Combinatorics.egsCoefficients`](../SeriesPositivity.lean#L31-L37) is a
  local statement for real exponential generating functions.
  [Normalization](Bridge.lean#L53) identifies $c_n$ with $n!$ times the
  ordinary rational inverse coefficient embedded in ℝ.

## Why an even gap works

For a fixed gap, keeping every later even term and dropping every later odd
term gives the largest denominator coefficient by coefficient. Call it $F$.
For the given denominator $G$, the proof constructs a series $g$ with
nonnegative coefficients, constant term one and $Fg\preceq 1$ in
coefficientwise order. Then $1-Gg$ has nonnegative coefficients and zero
constant term. The identity $G^{-1}=g+(1-Gg)G^{-1}$ proves the claim by
induction on degree.

The [proof note](NOTE.md) explains the direct multipliers for gaps 2, 4, 6 and 8,
the finite checks with tail bounds for even gaps 10 through 238 and the
uniform argument from gap 240 onward. An **odd** first gap can fail.
For $A=\lbrace 1\rbrace$ and $B=\lbrace 2\rbrace$, the first gap is three and the
[fourth ordinary coefficient](Controls.lean#L22) is $-1/4$, so $c_4=-6$.

## Scope and credit

John Engbers, David Galvin and Cliff Smyth,
[Reciprocals of thinned exponential series](https://arxiv.org/abs/2303.14057v2),
*Australasian Journal of Combinatorics* **89** (2024), 61–96.
The extremal reduction, positive multiplier method and cases $m=1,2$ are
due to the authors. See [Corollary 5.2](https://ajc.maths.uq.edu.au/pdf/89/ajc_v89_p061.pdf#page=28)
and [Theorems 5.3–5.4](https://ajc.maths.uq.edu.au/pdf/89/ajc_v89_p061.pdf#page=29).

The [definitions](Basic.lean) and [conjecture](Bridge.lean) retain the
PaperLib contributors’ names and [Apache 2.0 license](../LICENSE).
Sources are [GeneratingSeries](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Analytic/GeneratingSeries.lean#L528-L533),
[ThinnedExp](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Analytic/ThinnedExp.lean#L82-L86)
and [Pringsheim](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Analytic/Pringsheim.lean#L66-L68).
Compile separately from PaperLib to avoid name collisions in `PowerSeries`
and `Combinatorics`.

## Verify

Import `SeriesPositivity` or `FormalResolutions`. Run `bash scripts/check.sh --wfail`
at the repository root with Lean 4.36.0 and the pinned Mathlib revision.
The first build includes 115 kernel reductions in [Certificate.lean](Certificate.lean)
and may take several minutes. Later builds can reuse compiled modules.

The [consumer](../scripts/series-positivity/Consumer.lean) checks both types,
the coefficient conventions and axiom dependencies. The [witness](../scripts/series-positivity/Witness.lean)
constructs the real coefficients for arbitrary tails and checks the odd-gap
example. The [negative controls](../scripts/series-positivity/mutations.py)
require Lean to reject a negated rational claim and a changed constant term.
Set `STATEMENT_LINT` to a compatible external statement linter for strict diagnostics.
