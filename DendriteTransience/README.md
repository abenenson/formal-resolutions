# Dendrite transience

Let r be the rate of leaf retraction, g the total rate of growth at a leaf
and b the rate at which a missing sibling appears. Assume all three rates
are positive and constant. If **r < g + √(2bg)**, then from every finite start
the embedded chain almost surely visits each tree only finitely often.
Its exponential holding times almost surely sum to infinity.

| Question | Formal statement | Provenance |
| --- | --- | --- |
| [Nugent, Page and Andreae, arXiv:2612.18738v1, §8, Figure 11](https://arxiv.org/pdf/2612.18738v1#page=30) | [supercritical, white_region, boundary](Results.lean) | Self-contained Mathlib formalization of source paper |

The paper calls this regime supercritical. At g = 1 its conjecture concerns
the white strip b > 2 and 3 < r < 1 + √(2b). Restoring units gives b > 2g
and 3g < r < g + √(2bg). The theorem `boundary` covers the edge
r = 3g for b > 2g. The critical curve r = g + √(2bg) remains excluded.

## Model and proof

[Tree and Q](Basic.lean) follow [§§2–2.2](https://arxiv.org/pdf/2612.18738v1#page=3).
Even a single child has a left or right slot. A leaf gains a specified child
at rate g/2. A missing sibling appears at rate b. A nonroot leaf retracts
at rate r. The final vertex stays. The [reversible weight](Rates.lean)
has a factor x = g/(2r) per unary node and y = xb/r per binary node.
Each edge has conductance r times the larger tree’s weight, as in
[Proposition 5.1](https://arxiv.org/pdf/2612.18738v1#page=13) and
[Appendix C.4](https://arxiv.org/pdf/2612.18738v1#page=42).

Fix a left subtree and let the right subtree vary. These copies have disjoint
internal edges. Their conductance multipliers sum to Z over a height cap.
Raising that cap replaces Z by y + 2xZ + Z². In the supercritical regime
each increment has a positive lower bound, so a finite family reaches Z ≥ 4.
[Induction on support height](Energy.lean) then bounds the squared root value
of any finitely supported function by 4B times its energy for a fixed B > 0.

[Independent random maps](Law.lean) realize every cylinder of the chain.
Applying the bound to [finite-horizon hits](Escape.lean) gives probability
at least 1/(4Bg) of avoiding the singleton forever **after the first jump**
from it. A finite path extends positive escape to each target. Summing
disjoint last-visit probabilities gives finite expected visits from every start.

[Independent unit exponentials](Clocks.lean) divided by successive total rates
give jump times Sₙ. For m initial vertices and C = g + b + r, the rate before
jump i + 1 is at most C(m + i). The Laplace factors telescope, giving
Pr(Sₙ ≤ t) ≤ exp(Ct)m/(m + n) and ruling out explosion.

The formal claims cover the embedded chain and non-explosion. They exclude
a deterministic-time Markov or càdlàg path construction, extinction,
depth-dependent rates and the paper’s stationary-distribution theorem.

## Verify

From the repository root, run `bash scripts/check.sh --wfail`.
The [consumer](../scripts/dendrite-transience/Consumer.lean) checks the types of
the transience and non-explosion statements. The script also audits axiom dependencies
and runs the [negative controls](../scripts/dendrite-transience/mutations.py).
