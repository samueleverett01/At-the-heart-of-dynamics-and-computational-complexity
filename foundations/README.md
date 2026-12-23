# Correspondences in computational and dynamical complexity

**Samuel Everett** · [Project overview](../README.md) · [Generalized telic problems](../generalized-telic-problems/) · [Lean proofs and audits](../VERIFICATION.md)

Let $T$ be a self-map of a space $X$, and suppose we are given a subset $B$ of $X$, a finite collection of initial conditions $x_1,\ldots,x_k$ and a positive integer $n$. In Part I we are interested in determining whether $T^n(x_i)\in B$ for some $i$. In Parts II and III we consider two versions of the problem of finding such an $i$.

| Paper | Manuscript | LaTeX source |
| --- | --- | --- |
| I. Finite telic problems | [PDF](01-finite-telic-problems/CCDSI.pdf) | [TeX](01-finite-telic-problems/CCDSI.tex) |
| II. Entropy and telic search reductions | [PDF](02-forcing-complex-reductions/CCDSII.pdf) | [TeX](02-forcing-complex-reductions/CCDSII.tex) |
| III. Search complexity is dynamical complexity | [PDF](03-search-time/search-time.pdf) | [TeX](03-search-time/search-time.tex) |

## I. Finite telic problems

Suppose, for instance, that $T$ is a piecewise monotone map of the unit interval and that $B$ is an interval. On each interval of monotonicity of $T^n$ the inverse image of $B$ is again an interval, possibly empty. Thus, given the itinerary of a solution, it suffices to determine whether a certain interval contains any of the prescribed initial conditions. We impose conditions on the choice of initial conditions which allow us to do this in polynomial time.

Conversely, when $T^n$ maps a number of intervals across $B$, we can use the choice of an interval to specify a certificate for a polynomial-time verifier. In Sections 4 and 5 we make use of these two observations to relate the length of a certificate to the topological entropy of $T$.

**[Theorem 1.2](01-finite-telic-problems/CCDSI.pdf#page=3).** Suppose $T$ is Lipschitz, piecewise monotone and efficiently discretizable, with topological entropy $h>0$ in base two. Suppose further that we can determine in polynomial time the interval of monotonicity containing a given iterate, as specified in Part I. The finite telic problems coming from $T$ are precisely the unary languages admitting polynomial-time verifiers with certificates of length at most

$$
\min\{h,1\}n+O(\log n)
$$

on input $1^n$. The bound of one bit per iterate is due to there being only $2^n+1$ choices of initial condition.

In [Theorem 1.4](01-finite-telic-problems/CCDSI.pdf#page=3) we construct a real-analytic Morse–Smale diffeomorphism of a surface for which every finite telic problem of the tent map can be realized in an arbitrarily small neighborhood of a sink. Although the initial conditions approach one another under iteration, we can distinguish on which side of the boundary of the target their iterates lie, since we increase the precision of the discretization with $n$ (Section 5.6).

## II. Entropy and telic search reductions

Suppose we wish to replace the search problem coming from an interval map $T$ by one coming from the identity, retaining precisely the same solutions. For example, let $T(x)=2\min\{x,1-x\}$ and take $B=[0,1/2]$. Of the three initial conditions $0,1/2,1$, the first and last are carried into $B$ by $T$, whereas the second is not. No interval contains precisely the first and last of these three points.

More generally, upon allowing a union of intervals as target for the identity, we require one interval for each maximal block of consecutive solutions in the ordered set of initial conditions. In [Theorem 1.2](02-forcing-complex-reductions/CCDSII.pdf#page=4) we relate the growth of the maximum number of such blocks to the topological entropy of $T$.

In Sections 3–5 we consider reductions between two interval maps $T$ and $S$ in the Blum–Shub–Smale model over $\mathbb R$. We allow a change of initial conditions by a homeomorphism and a change of target interval depending on $n$. Under the bounded time hypotheses of [Theorem 1.1](02-forcing-complex-reductions/CCDSII.pdf#page=4), the existence of a natural search reduction preserving all solutions at time $n$ implies $h_{\rm top}(T)\leq h_{\rm top}(S)$.

## III. Search complexity is dynamical complexity

Let $f$ be a homeomorphism of a closed connected Riemannian manifold. We are given a cell in which each $x_i$ lies and are told that $f^t(x_i)=b$ for some $i$. Neither $b$ nor the exact positions of the $x_i$ are known to us. We wish to find any such $i$.

Upon querying $i$ we are given zero if $f^t(x_i)=b$, and otherwise one plus the number of $j$ for which $f^t(x_j)$ is strictly closer to $b$ than is $f^t(x_i)$. We count the number of queries, allowing an arbitrary amount of computation between successive queries. For example, suppose there are $k$ instances with distinct unique solutions for which each unsuccessful query of a given label receives the same answer. In the worst case we require at least $k-1$ queries, since each unsuccessful query eliminates at most one possibility.

For a volume-preserving $C^{1+\alpha}$ diffeomorphism we obtain exponential query complexity at some linear time if and only if some invariant measure has a positive Lyapunov exponent ([Theorem A](03-search-time/search-time.pdf#page=3)).

In [Theorem E](03-search-time/search-time.pdf#page=6) we suppose the target is known exactly and the cost of search at time one is given as a function of the target for an unbounded set of resolutions. From these functions we recover $f^{-1}$ up to composition on the left by an element of a finite group. In [Theorem F](03-search-time/search-time.pdf#page=6) we consider an Anosov diffeomorphism of the two-torus preserving a probability measure comparable to area. Upon specifying the target to a prescribed precision we obtain formulas for the exponential growth rates of the cost at almost every point, of the mean cost and of the maximum cost.

In [Theorem G](03-search-time/search-time.pdf#page=7) we compare the search problems of hyperbolic automorphisms $A,B$ of the flat two-torus in affine charts. With the overhead allowed there, the problems of $A$ reduce to those of $B$ if and only if $h_{\rm top}(A)\leq h_{\rm top}(B)$. More generally, for two automorphisms of the same flat torus diagonalizable over $\mathbb C$, mutual reducibility is equivalent to equality of their Lyapunov exponents, counted with multiplicity.

### The precision of the initial conditions

Consider the product of $f$ with the identity map of the circle. Although the circle coordinate of each point remains fixed, it enters into each comparison of distances. Suppose we specify the target in the manifold to within a fixed multiple of the mesh size and its circle coordinate exactly. We give the circle coordinate of each initial condition half as many bits of precision as the other coordinates.

In dimension at least two the cost of adaptive search on the product is then comparable, upon adding one to each cost, to the cost of search on the original manifold when we must specify all queries in advance ([Theorem 11.2](03-search-time/search-time.pdf#page=61)). In [Theorem 11.3](03-search-time/search-time.pdf#page=62) we obtain entropy formulas for the cost at a typical point, its mean and its maximum. We make use of the comparison with nonadaptive search in the paper on [entropy rigidity](../applications/entropy-rigidity/).

[Theorem 12.1](03-search-time/search-time.pdf#page=63) relates polynomial-time search to the loss of precision in computing the inverse. At equal precisions, for $f$ of class $C^{1+\alpha}$, search on the product has exponential query complexity at some linear time if and only if an ergodic invariant measure of $f$ has a negative Lyapunov exponent ([Theorem 13.1](03-search-time/search-time.pdf#page=67)). For search on the original manifold in dimension at least two, exponential complexity requires two distinct Lyapunov exponents of the same ergodic invariant measure ([Corollary 13.6](03-search-time/search-time.pdf#page=72)).

### A common description of an orbit

In [Section 15](03-search-time/search-time.pdf#page=78) we consider a collection of searches with the same target and different starting times. We allow ourselves to use a single description of the orbit in all the searches. Requiring that all the searches succeed on a common set of targets of prescribed measure can increase the number of queries required.

In [Theorem I](03-search-time/search-time.pdf#page=9) we relate the rate at which we must supply information about the orbit to the partial entropies. [Theorems 15.1 and 15.2](03-search-time/search-time.pdf#page=80) give the bounds for a common description, and we give the [construction of the code](03-search-time/search-time.pdf#page=89) in the proof. In [Theorem 15.8](03-search-time/search-time.pdf#page=93) we consider a single search with and without an additional observation. In [Theorem 15.9](03-search-time/search-time.pdf#page=95) we obtain a lower bound on the information required to specify one point of an invariant joining given the other.
