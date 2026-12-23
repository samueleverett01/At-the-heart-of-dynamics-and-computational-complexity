# Correspondences in computational and dynamical complexity

**Samuel Everett** · [Project overview](../README.md) · [Generalized telic problems](../generalized-telic-problems/) · [Lean proofs and audits](../VERIFICATION.md)

Consider a target and a finite set of candidate initial conditions. Which candidates will land in the target after a given number of iterations? The three papers change what we are allowed to know about the candidates and what counts as a solution.

| Paper | What the problem asks | Start with |
| --- | --- | --- |
| I. [Finite telic problems](01-finite-telic-problems/finite-telic-problems.pdf) · [TeX](01-finite-telic-problems/finite-telic-problems.tex) | Decide whether there is a hit at the prescribed precision. | Theorems 1.2 and 1.4, then §§4–5 |
| II. [Entropy and telic search reductions](02-forcing-complex-reductions/CCDSII.pdf) · [TeX](02-forcing-complex-reductions/CCDSII.tex) | Replace one search by another while preserving the witnesses. | Theorem 1.1, then §§3–5 |
| III. [Search complexity is dynamical complexity](03-search-time/search-time.pdf) · [TeX](03-search-time/search-time.tex) | Return a successful label using only ranks of distances to a hidden target. | Theorems A, E, F, G and I, then §§2–3 |

## I. How much can an itinerary certify?

Let $h$ be topological entropy in bits. For a Lipschitz, piecewise monotone interval map with positive entropy, efficient discretization and the polynomial-time branch test of Part I, the finite telic languages are exactly the unary languages with polynomial-time verifiers using at most

$$
\min(h,1)n+O(\log n)
$$

certificate bits on input $1^n$. There are only $2^n+1$ initial labels, which explains the cap. The surface example in §5.6 illustrates a different source of information. Near a sink, two points can approach one another while an increasingly precise observation still distinguishes the sides of a target boundary.

## II. Why insist on all the witnesses?

An interval containing both 0 and 1 contains their midpoint. A target for a nonmonotone map can admit the two endpoints and exclude the midpoint. Replacing that target by one interval for the identity already fails this small test. If we were allowed to keep just one successful point, the obstruction would disappear.

The natural search reductions of Part II formalize this distinction for interval maps with bounded-time real computation. Preserving every witness at the same time horizon forces an entropy inequality. The choice of reduction is essential to that conclusion.

## III. How much does a failed trial tell us?

At least one candidate hits the target. A trial returns zero on success and otherwise reports one plus the number of candidates ending strictly closer. Only queries are charged. If many different solutions are consistent with the same replies away from their labels, each failed trial may rule out just one more label.

For hyperbolic automorphisms of the flat two-torus in affine charts, the order of reductions in [Theorem G](03-search-time/search-time.pdf#page=7) agrees with the order of the topological entropies. More generally, two automorphisms of the same flat torus in affine charts, diagonalizable over the complex numbers, reduce to one another with the specified overhead if and only if their Lyapunov exponents agree, counting multiplicities.

## The precision of an observation

What happens if we adjoin a circle coordinate and leave it fixed throughout the motion? In dimension at least two, localize the target to one mesh size, specify its circle coordinate and give the stationary coordinate of each candidate half as many bits of precision. The cost of adaptive search on the product is then comparable, after adding one to each cost, to the cost of a single batch of queries on the original manifold ([Theorem 11.2](03-search-time/search-time.pdf#page=61)). The typical cost, the mean and the maximum then give three different entropy formulas ([Theorem 11.3](03-search-time/search-time.pdf#page=62)). The comparison with one batch is used in [entropy rigidity](../applications/entropy-rigidity/).

[Theorem 12.1](03-search-time/search-time.pdf#page=63) relates polynomial-time search to the loss of precision in computing the inverse. At equal precisions the product has hard search exactly when an ergodic invariant measure of the original diffeomorphism has a negative Lyapunov exponent ([Theorem 13.1](03-search-time/search-time.pdf#page=67)). For the original search in dimension at least two, hardness requires two distinct exponents of a single ergodic invariant measure ([Corollary 13.6](03-search-time/search-time.pdf#page=72)).

## Orbit information

In [§15 of Part III](03-search-time/search-time.pdf#page=78) we use a single description of an orbit in searches begun at many different times. [Theorem I](03-search-time/search-time.pdf#page=9) relates the cost of these searches to the partial entropies. Requiring success on one set of targets at every time can cost more than allowing the set to vary with the time.

| Question | Result |
| --- | --- |
| How much information can the same description supply at all starting times? | [Theorems 15.1 and 15.2](03-search-time/search-time.pdf#page=80) and the [construction of the code](03-search-time/search-time.pdf#page=89) |
| What is the cost of a single search with or without an observation? | [Theorem 15.8](03-search-time/search-time.pdf#page=93) |
| For an invariant joining, how accurately does one point specify the other? | [Theorem 15.9](03-search-time/search-time.pdf#page=95) |
