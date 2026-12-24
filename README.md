**Samuel Everett**

> This repository contains papers developing a theory I have been working on for the better part of my Ph.D. at the University of Chicago. In its most essential form, the theory associates computational problems with dynamical systems and establishes precise relationships between the computational complexity of these problems and the intrinsic complexity of the underlying dynamics.
>
> The ultimate goal of this theory is to develop techniques whereby complexity classes can be separated by proving two dynamical systems have different behavior. The papers in this repository take the first steps toward achieving this goal.
>
> Indeed, the Compatibility Theorem in the generalized telic problems paper, for example, shows something very close to this: *There exist two dynamical systems with the same fixed points that are topologically conjugate on the complement of their fixed points. Whether they are topologically conjugate on the entire space is equivalent to  $\mathsf{P}=\mathsf{NP}.$*
>
> The papers in the 'foundations' folder, as well as the paper in the 'generalized-telic-problems' folder, are exclusively concerned with developing these kinds of ideas.
>
> The papers in the 'applications' folder develop results in both dynamical systems and computational complexity that are in many ways a consequence of the wellspring of ideas this theory produces. The main proofs of these applications results do not critically rely on the theory developed here, however the ideas and techniques used very much come from working in this framework.
>
> **AI Usage.** The three papers in the 'foundations' folder, while originally 100% human written, have now been edited and improved by AI. I used AI lightly in editing the first two papers, and heavily in editing and writing the third paper. The generalized-telic-problems paper is at present mostly AI written (this will change), however I had a heavy hand in developing the definitions, proof techniques, and main results. In contrast, the three papers in 'applications' are almost totally AI generated and my role was to simply point ChatGPT Astra in a direction and give it the shape of a result I wanted along with the shape of a proof technique I had in mind.

# Telic problems in computation and dynamics

Let $(X,T)$ be a dynamical system, $B$ a subset of $X$, and $x_1,\ldots,x_k$ a collection of initial conditions. Given a positive integer $n$, we wish to determine whether

$$
T^n(x_i)\in B
$$

for some $1\leq i\leq k$. In the search version of the problem we wish additionally to exhibit such an $i$, should one exist. We refer to problems of this form as *telic problems*, from the Greek *telos*, meaning end or goal.

Suppose, for instance, that $T$ is the tent map of the unit interval. The $n$th iterate of $T$ maps each of $2^n$ intervals monotonically onto the unit interval. Thus in specifying an interval in which to search for an initial condition we have at our disposal $n$ bits. In [Part I](#11-finite-telic-problems) we show how to make use of these bits to specify a certificate for a polynomial-time verifier. We also construct a real-analytic Morse–Smale diffeomorphism of a surface having as its only nonwandering points a source and a sink. Every telic problem of the tent map can be realized in an arbitrarily small neighborhood of the sink.

One of the aims of this work is to distinguish dynamical systems by studying reductions between their associated telic problems. In the foregoing example the two systems are equivalent under polynomial-time reductions, although the tent map has positive topological entropy and the diffeomorphism has entropy zero. Suppose, however, that in reducing one search problem to another we require that every solution of the first problem be retained. In [Part II](#12-entropy-and-telic-search-reductions) we show that a difference in topological entropy can force us to use exponentially many target intervals in place of one. For the search problems and reductions of [Part III](#13-search-complexity-is-dynamical-complexity), two hyperbolic automorphisms of the two-torus are equivalent if and only if they have the same topological entropy.

Conversely, starting with a computational problem we may use the classification theory of dynamical systems to study its complexity. For example, to the problem of finding a satisfying assignment of a Boolean formula we associate two dynamical systems $Y$ and $X$ and a projection $\pi:Y\to X$. We wish to assign to each ergodic measure of entropy zero on $X$ an ergodic measure of entropy zero on $Y$ projecting to it. In [Section 2.1](#21-associating-dynamical-systems-to-computational-problems) we show that such a choice can be made continuously if and only if $\mathsf P=\mathsf{NP}$.

The three parts of *Correspondences in computational and dynamical complexity* can be read in any order, as can the three applications.

| Paper | Manuscript | LaTeX source |
| --- | --- | --- |
| [I. Finite telic problems](#11-finite-telic-problems) | [PDF](foundations/01-finite-telic-problems/CCDSI.pdf) | [TeX](foundations/01-finite-telic-problems/CCDSI.tex) |
| [II. Entropy and telic search reductions](#12-entropy-and-telic-search-reductions) | [PDF](foundations/02-forcing-complex-reductions/CCDSII.pdf) | [TeX](foundations/02-forcing-complex-reductions/CCDSII.tex) |
| [III. Search complexity is dynamical complexity](#13-search-complexity-is-dynamical-complexity) | [PDF](foundations/03-search-time/search-time.pdf) | [TeX](foundations/03-search-time/search-time.tex) |
| [Generalized telic problems in computation and dynamics](#2-generalized-telic-problems) | [PDF](generalized-telic-problems/generalized-telic-problems.pdf) | [TeX](generalized-telic-problems/generalized-telic-problems.tex) |
| [Parallel SAT answers are polynomially enumerable exactly when P = NP](#31-parallel-sat-and-p-versus-np) | [PDF](applications/parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.pdf) | [TeX](applications/parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.tex) |
| [Average-case quantum circuit lower bounds for APP](#32-average-case-quantum-circuit-lower-bounds-for-app) | [PDF](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf) | [TeX](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.tex) |
| [Entropy rigidity for area-preserving surface diffeomorphisms](#33-entropy-rigidity-for-area-preserving-surface-diffeomorphisms) | [PDF](applications/entropy-rigidity/entropy-rigidity.pdf) | [TeX](applications/entropy-rigidity/entropy-rigidity.tex) |

[Open problems](#4-open-problems) · [Focused editions, companion notes and Lean proofs](#5-focused-editions-companion-notes-and-lean-proofs)

## Main results

1. In [Part I](foundations/01-finite-telic-problems/CCDSI.pdf#page=4) we construct a dynamical system on an ellipsoid for which all orbits save one converge to the same fixed point. In every neighborhood of this point there is a single telic decision problem to which all finite telic decision problems, including those coming from other dynamical systems, are polynomial-time reducible.

2. Suppose we mark on a grid of the unit interval those points carried into a given interval after $n$ iterates. For each $n$ take the largest number of blocks of consecutive marked points we can obtain by varying the target interval. For the maps and grids of [Part II](foundations/02-forcing-complex-reductions/CCDSII.pdf#page=4) the exponential growth rate of this number is precisely the topological entropy of the map.

3. Let $f$ be a homeomorphism of a closed connected manifold. Suppose we are given the target exactly and wish to find an initial condition carried to it by a single application of $f$. In the model of [Part III](foundations/03-search-time/search-time.pdf#page=6) the maximum number of queries required, taken over all targets, is independent of $f$ and bounded independently of the resolution. Nevertheless, knowing how many queries are required for each target at arbitrarily fine resolutions determines $f$ up to finitely many possibilities.

4. Two distinct periodic orbits of a dynamical system are necessarily disjoint. Suppose now we take limits of periodic orbits, regarding each orbit as a set of points. In [the generalized telic problems paper](generalized-telic-problems/generalized-telic-problems.pdf#page=21) we construct a system for which no such limit properly contains another if and only if $\mathsf{NP}=\mathsf{coNP}$.

5. In [the same paper](generalized-telic-problems/generalized-telic-problems.pdf#page=28) we construct a dynamical system in which every orbit converges to a fixed point in forward time and to a fixed point in backward time. From the space and the map alone we can recover, up to isomorphism, the entire class of polynomial-time computable functions on binary strings.

6. On this same space we can define a second map having precisely the same fixed points as the first. The two maps are topologically conjugate on the complement of their fixed points. They are topologically conjugate on the entire space if and only if $\mathsf P=\mathsf{NP}$ ([Compatibility Theorem](generalized-telic-problems/generalized-telic-problems.pdf#page=33)). We impose no computability condition on the conjugacy.

We give a more detailed account of these results in [Section 1](#1-correspondences-in-computational-and-dynamical-complexity) and [Section 2](#2-generalized-telic-problems) below, referring the reader to the individual papers for the precise statements and proofs. The three applications are described in [Section 3](#3-applications).

## 1. Correspondences in computational and dynamical complexity

### 1.1. Finite telic problems

In [the first paper](foundations/01-finite-telic-problems/CCDSI.pdf) we work in the Turing model of computation. We shall say, informally, that a dynamical system $(X,T)$ is *efficiently discretizable* if, given a discretized initial condition $x$ and positive integers $n$ and $r$ written in unary, we can compute $T^n(x)$ rounded to precision $r$ in polynomial time.

For simplicity suppose $X=I=[0,1]$, and put

```math
I_n=\left\{j/2^n\mid j\in\mathbb Z,\ 0\leq j\leq 2^n\right\}.
```

For each $n$ fix a map $g^{(n)}:I_n\to I$ specifying the initial conditions, and a target set $B^{(n)}$. A finite telic problem coming from $(I,T)$ asks, on input $1^n$, whether there exists an $s\in I_n$ such that, at the prescribed precision,

$$
T^n(g^{(n)}(s))\in B^{(n)}.
$$

We require, among other things, that we can determine in polynomial time whether a given rational interval contains any of the prescribed initial conditions, and find one if it does. Otherwise we could encounter considerable difficulty already in solving the problems coming from $(I,\mathrm{Id})$.

Suppose $T$ is piecewise monotone. If we knew the itinerary of a point witnessing an affirmative answer, we would have only to search an interval on which $T^n$ is monotone. Thus, by considering all possible itineraries we obtain a bound on the runtime of a decider in terms of the topological entropy of $T$. Conversely, if a number of intervals are mapped by $T^n$ across the same target interval, we can use the choice of one of these intervals to specify a certificate for a polynomial-time verifier. We obtain the following correspondence.

**[Theorem 1.2](foundations/01-finite-telic-problems/CCDSI.pdf#page=3).** Let $T$ be Lipschitz, piecewise monotone and efficiently discretizable, with topological entropy $h>0$ in base two. Suppose we can determine in polynomial time the interval of monotonicity containing a given iterate, as specified in Part I. Then the telic problems coming from $(I,T)$ are precisely the unary languages verifiable in polynomial time with certificates of length at most

$$
\min\{h,1\}n+O(\log n)
$$

on input $1^n$.

The restriction to one bit per iterate is simply due to there being $2^n+1$ possible choices of $s$. A single fixed target interval suffices. Furthermore, upon allowing polynomial-time reductions, every system satisfying the hypotheses of the theorem is equivalent to the tent map $T(x)=2\min\{x,1-x\}$.

In the construction of [Theorem 1.4](foundations/01-finite-telic-problems/CCDSI.pdf#page=4) we displace the initial points near the sink slightly to one side or the other of a curve according as the corresponding certificate is accepted or rejected. As the points approach the sink they rotate, and the curve is chosen so that after $n$ iterates the two sets of points lie on opposite sides of the boundary of the target. Although the points approach one another, we are at the same time increasing the precision of the discretization.

As a consequence, the assertion that every finite telic problem coming from an efficiently discretizable Morse–Smale system is solvable in polynomial time is equivalent to $\mathsf E=\mathsf{NE}$ ([Corollary 5.17](foundations/01-finite-telic-problems/CCDSI.pdf#page=29)).

### 1.2. Entropy and telic search reductions

Our starting point in [the second paper](foundations/02-forcing-complex-reductions/CCDSII.pdf) is the observation that a conjugacy gives rise to a particularly simple reduction between telic problems. Indeed, if $\varphi\circ T=S\circ\varphi$ for a homeomorphism $\varphi:I\to I$, then for every closed interval $J\subseteq I$,

$$
T^n(x)\in J\quad\Longleftrightarrow\quad S^n(\varphi(x))\in\varphi(J).
$$

Suppose now that we allow ourselves to transform the initial conditions and the target intervals independently, to transform the latter differently for each $n$, and to require the equivalence only on a finite set. More explicitly, given homeomorphisms $g,\hat g$ of $I$, we seek a sequence of maps $\eta_n$ of the collection of closed subintervals of $I$ into itself such that for all $x\in I_{n^2}$ and all $J$,

$$
T^n(g(x))\in J\quad\Longleftrightarrow\quad
S^n(\hat g(x))\in\eta_n(J).
$$

We work in the Blum–Shub–Smale model over $\mathbb R$, and suppose $T,S,g$ and $\hat g$ are computable in bounded time. Even allowing an arbitrary amount of time to compute the $\eta_n$, the existence of such a reduction implies $h_{\rm top}(T)\leq h_{\rm top}(S)$ ([Theorem 1.1](foundations/02-forcing-complex-reductions/CCDSII.pdf#page=4)).

To see where the entropy enters, take $S=\hat g=\mathrm{Id}$ and allow the image of $J$ to be a union of intervals. The least number of intervals required is just the number of blocks of consecutive solutions in the ordered set $I_{n^2}$. Denoting the maximum of this number over $J$ by $Q_n$, we obtain by [Theorem 1.2](foundations/02-forcing-complex-reductions/CCDSII.pdf#page=4) that

$$
\lim_{n\to\infty}\frac{1}{n}\log Q_n=h_{\rm top}(T).
$$

For instance, for the logistic map $T(x)=4x(1-x)$ we require $2^{n+o(n)}$ intervals in the worst case. It is instructive to take $g(x)=x^2$ and $J=[0,1/2]$. For a reduction to a system of smaller entropy using a single interval and introducing no extraneous solutions, the proportion of solutions retained tends to zero ([Theorem 5.6](foundations/02-forcing-complex-reductions/CCDSII.pdf#page=19)). Nevertheless, if all we wish to do is exhibit a solution, $x=0$ will do for every $n$.

Even for two polynomial-time solvable problems, coming from a rigid rotation and the identity, the maps composing a reduction which is permitted to discard solutions can be forced to be discontinuous for all sufficiently large $n$ ([Theorem 1.3](foundations/02-forcing-complex-reductions/CCDSII.pdf#page=4)). We also obtain a lower bound of $n^2/4-O(1)$ on the multiplication depth of branch-free arithmetic circuits with binary $+$ and $\times$ gates solving a particular search problem coming from the doubling map of the circle ([Theorem 5.12](foundations/02-forcing-complex-reductions/CCDSII.pdf#page=23)).

### 1.3. Search complexity is dynamical complexity

In [the third paper](foundations/03-search-time/search-time.pdf) we consider a different model of computation. Let $f$ be a homeomorphism of a closed connected Riemannian manifold $M$. To each point of a grid of mesh $2^{-m}$ we associate an initial condition $x_i$ lying within a prescribed multiple of $2^{-m}$ of the grid point. We call the set of permissible positions of $x_i$ its *cell*. Notice that the cells may overlap. We are told that $f^t(x_i)=b$ for some $i$, and are to return any such $i$. Both the target $b$ and the exact positions of the $x_i$ are unknown to us.

We may query an index $i$, in which case we are given zero if $f^t(x_i)=b$, and otherwise one plus the number of initial conditions whose $t$th iterates lie strictly closer to $b$ than does $f^t(x_i)$. We denote by $\mathcal H(f^t,m)$ the least number of queries sufficient to solve every such problem at time $t$ and resolution $m$. We place no restriction whatsoever on the computation performed between successive queries.

**[Theorem A](foundations/03-search-time/search-time.pdf#page=3).** Let $f$ be a volume-preserving $C^{1+\alpha}$ diffeomorphism. The following are equivalent.

1. There exist a positive integer $C$ and an $a>0$ such that $\mathcal H(f^{Cn},n)\geq 2^{an}$ for infinitely many $n$.
2. Some invariant measure of $f$ has a positive Lyapunov exponent.
3. The system is universal, i.e. the telic problems of every system reduce to those of $f$ with bounded query overhead, upon rescaling time and resolution as in Part III.

On a surface the three conditions are additionally equivalent to the existence of a hyperbolic periodic point. To get an idea of how a single saddle can give rise to an exponential lower bound, consider a collection of initial conditions approaching the saddle along its stable manifold. By varying the positions of the initial conditions within their respective cells we can arrange $k$ instances having distinct unique solutions, for which the answer to any unsuccessful query is independent of the instance. Thus each unsuccessful query eliminates at most one of the $k$ possibilities, and in the worst case we require at least $k-1$ queries. The dynamical part of the argument consists in showing that we can take $k$ exponentially large.

Suppose now that $f$ is a $C^1$ diffeomorphism with positive topological entropy. We obtain exponential search cost even without an invariant volume. In fact, if $T_m/m\to\infty$, the proportion of times $1\le t\le T_m$ for which the cost is at least a constant multiple of $2^m$ tends to one. This holds as well for randomized queries with bounded error, and for quantum queries with $2^{m/2}$ in place of $2^m$ ([Theorem 14.4](foundations/03-search-time/search-time.pdf#page=77)).

We now compare the search problems coming from two dynamical systems. To reduce the first problem to the second we must be able to answer each query of the second by making queries of the first. Furthermore, a single map of labels, independent of the instance, must carry solutions of the second problem to solutions of the first. The maximum number of queries of the first required to answer one query of the second is the *overhead* of the reduction. Suppose we allow a bounded number of additional iterates and bits of resolution, with overhead linear in the time and resolution. For hyperbolic automorphisms $A,B$ of the two-torus we obtain

$$
A\text{ reduces to }B\quad\Longleftrightarrow\quad
h_{\rm top}(A)\leq h_{\rm top}(B).
$$

More generally, two automorphisms of the same flat torus presented in affine charts and diagonalizable over $\mathbb C$ reduce to one another if and only if they have the same Lyapunov exponents with the same multiplicities ([Theorem G](foundations/03-search-time/search-time.pdf#page=7)). Already on the three-torus there are pairs of automorphisms neither of which reduces to the other. For automorphisms all of whose eigenvalues have modulus one, a modified notion of reduction gives a classification by the sizes of the Jordan blocks.

The query complexity itself can change by an exponential factor under a smooth conjugacy. For example, let $A(x,y)=(2x+y,x+y)\pmod 1$ and let $h$ denote its entropy in bits. At resolution $m=\lceil 2ht\rceil$, the search cost of $A$ is of order $2^{ht}$, whereas for a suitable $C^\infty$ conjugate of $A$ it is $O(t)$ ([Theorem D](foundations/03-search-time/search-time.pdf#page=5)). Conversely, there is a continuum of area-preserving homeomorphisms of the two-torus of entropy zero, all attaining the largest possible upper exponential growth rate at each linear resolution, no two of which embed into one another at the same times and resolutions with subexponential overhead ([Corollary 9.10](foundations/03-search-time/search-time.pdf#page=54)).

### 1.4. Recovering a dynamical system from the complexity of search

Consider the particularly simple case in which we specify the target $b$ exactly and take $t=1$. Since $f$ is a homeomorphism, we need only consider the cells containing $f^{-1}(b)$. In fact the search cost is precisely one less than the number of such cells. Its maximum over $b$ is independent of $f$.

Fix an unbounded set of resolutions. In [Theorem E](foundations/03-search-time/search-time.pdf#page=6) we prove that knowledge of this bounded integer-valued function of $b$ at each of these resolutions determines $f^{-1}$ up to composition on the left by an element of a finite group of homeomorphisms. The group depends only on the presentation of $M$ and the set of resolutions. Applying the result to finitely many iterates we recover, in particular, the topological entropy of $f$, even when it is infinite.

For a $C^1$ diffeomorphism it is of interest to restrict $b$ to an arbitrarily small neighborhood of an Oseledets-regular point $x$. The same functions, given now for every positive iterate of $f$, determine all the Lyapunov exponents at $x$ with their multiplicities and the filtration for $f^{-1}$. Considering $f^{-1}$ as well we obtain the Oseledets splitting.

Now let $f$ be a $C^{1+\alpha}$ Anosov diffeomorphism of the two-torus preserving a probability measure $\nu$ comparable to area. Suppose the target is known to lie within a fixed small multiple of $2^{-2m}$ of $z$. Put $m=\lceil ct\rceil$, where $c$ exceeds half the largest Lyapunov exponent $\Lambda$ of an invariant measure of $f$. Writing $u_+=\max\{u,0\}$, the exponential growth rates in base two of the cost for $\nu$-almost every $z$, of its mean and of its maximum are, respectively,

$$
(h_\nu(f)-c)_+,\qquad (h_{\rm top}(f)-c)_+,\qquad (\Lambda-c)_+.
$$

Thus the mean can be exponentially greater than the cost at almost every point. In [Theorem F](foundations/03-search-time/search-time.pdf#page=6) we also show that the three quantities $h_\nu(f)$, $h_{\rm top}(f)$ and $\Lambda$ coincide if and only if $f$ is $C^1$ conjugate to an automorphism. We return to the equality of the two entropies for [arbitrary closed surfaces](#33-entropy-rigidity-for-area-preserving-surface-diffeomorphisms).

One can even obtain smooth conjugacy from bounds on the cost. Suppose $f$ is a $C^\infty$ diffeomorphism of a closed connected surface preserving a measure comparable to area. At resolution $m_n=cn+o(n)$, $c>0$, suppose the difference between the number of labels and the unrestricted search cost is subexponential in $n$, while the maximum cost upon localizing the target as above is itself subexponential. If this holds along any unbounded sequence of times, $f$ is smoothly conjugate to a hyperbolic toral automorphism of entropy $c$ in bits ([Theorem H](foundations/03-search-time/search-time.pdf#page=8) and [Corollary 10.7](foundations/03-search-time/search-time.pdf#page=60)).

### 1.5. Search, information and precision

Let $X$ be a point chosen according to an ergodic invariant probability measure $\mu$ of a $C^2$ diffeomorphism $f$. Put $Y_j=f^{-j}X$. For each $1\leq j\leq T$ we consider a search problem with target $X$ and time $j+n$. The orbit of a solution is thus of the form

$$
Y_{j+n}\xrightarrow{\ f^n\ }Y_j\xrightarrow{\ f^j\ }X.
$$

In the $j$th search we are given the position of $Y_j$ to a prescribed precision. In addition we are allowed to give all $T$ searches the same description of the orbit, consisting of $\lfloor rT\rfloor$ bits. We take $T/n\to\infty$ and require that all the searches succeed on a common set of targets of measure at least $p$, where $0<p<1$.

Consider, for example, the cat map of entropy $h$ with Lebesgue measure. Given the position of $Y_j$ to $m$ bits of precision, $m>hn$, there are of order $2^{hn}$ possibilities for the position of $Y_{j+n}$ to the same precision. Specifying $Y_j$ to an additional $sn$ bits per coordinate, $0<s<h$, reduces this number to order $2^{(h-s)n}$. Nevertheless, the least rate $r$ of a common description sufficient to make the cost of every search subexponential is still $h$.

More generally, at equal and sufficiently fine precisions the exponential growth rate of the number of queries per search is $(h_\mu(f)-r)_+$. With the additional $sn$ bits of precision the infimum of the positive rates $r$ giving subexponential cost is the entropy along the expanding directions of $f^{-1}$ with exponents greater than $s$ ([Theorem I](foundations/03-search-time/search-time.pdf#page=9)). Thus by varying the precision we recover the partial entropies. One code, read through successively longer prefixes, suffices for every such measure ([Theorems 15.1 and 15.2](foundations/03-search-time/search-time.pdf#page=80)). The partial entropies also give a [sharp lower bound](foundations/03-search-time/search-time.pdf#page=95) on the information needed to specify one position given the other in an invariant joining.

Even adjoining a coordinate on which the dynamics is trivial can change the complexity of search. For instance, let $f(x)=2x$ on the real projective line and let $\mathrm{Id}$ denote the identity map of the circle. For either map $O(1+m)$ queries suffice independently of the time. For $f\times\mathrm{Id}$ at time $Cm$, with $C>2$ an integer, we require at least a constant multiple of $2^m$ queries. Although the circle coordinate of each candidate remains fixed, it enters into every comparison of distances.

More generally, let $f$ be a $C^{1+\alpha}$ diffeomorphism. At equal precisions in the two coordinates the search for $f\times\mathrm{Id}$ has exponential query complexity at some linear time if and only if some ergodic invariant probability measure of $f$ has a *negative* Lyapunov exponent ([Theorem 13.1](foundations/03-search-time/search-time.pdf#page=67)). No hypothesis concerning preservation of volume is necessary.

Suppose now we give the circle coordinate half as many bits of precision. In dimension at least two, upon specifying the target in $M$ to within a fixed multiple of $2^{-m}$ and its circle coordinate exactly, the cost of adaptive search on the product is comparable, after adding one to each cost, to that of search on $M$ when all queries must be specified in advance ([Theorem 11.2](foundations/03-search-time/search-time.pdf#page=61)). For the finite families of torus diffeomorphisms considered in [Theorem 12.1](foundations/03-search-time/search-time.pdf#page=63), with both target coordinates unknown, we obtain a polynomial-time search algorithm if and only if the Lipschitz constants of the inverses of compositions of length $n$ are polynomially bounded in $n$. Equivalently, we can compute the inverses in polynomial time with a loss of only $O(\log(n+2))$ bits of precision.

## 2. Generalized telic problems

### 2.1. Associating dynamical systems to computational problems

In the preceding three papers we began with a dynamical system and associated to it a collection of computational problems. In [*Generalized telic problems in computation and dynamics*](generalized-telic-problems/generalized-telic-problems.pdf) we proceed in the opposite direction.

Consider, for instance, the problem of determining whether a point of $A$ is carried into $C$ by two iterates of $T$. We wish to solve simultaneously the equations and membership conditions

$$
y=T(x),\qquad z=T(y),\qquad x\in A,\quad z\in C.
$$

Similarly, to determine whether a Boolean circuit has a satisfying assignment, introduce a variable for each wire, write down the equation associated to each gate and set the output variable equal to one. In either case we call a simultaneous solution a *history*. A [generalized telic problem](generalized-telic-problems/generalized-telic-problems.pdf#page=13) is obtained by specifying which parts of a history are given, which we wish to determine, and the tests and computational resources at our disposal.

Let $R(x)$ denote the set of solutions of a search problem on input $x$. For the time being take $x$ to be a satisfiable Boolean formula and $y\in R(x)$ a satisfying assignment. Let $u=(u_i)_{i\in\mathbb Z}$ be a doubly infinite sequence of indices of variables. The transformation we consider is simply

$$
(x,y,u)\longmapsto (x,y,Tu),\qquad (Tu)_i=u_{i+1}.
$$

At time $i$ we may read the value assigned to the $u_i$th variable by $y$. Notice that we have fixed a satisfying assignment once and for all. For example, if $x$ asserts that two variables assume distinct values, each variable individually can be assigned the value zero, although we can never read two consecutive zeros by asking for the values of the first and second variables in succession.

So far we have simply supplied ourselves with a solution of the problem we wish to solve. The essential step is the choice of topology. Identify $(x,y,u)$ with the sequence of outcomes of all polynomial-time tests of $x,y$ and finitely many coordinates of $u$, and take the closure in the product topology. Denote the resulting space by $Y_R$. Proceeding in exactly the same manner with $(x,u)$ we obtain a space $X$ and a [projection](generalized-telic-problems/generalized-telic-problems.pdf#page=17) $\pi:Y_R\to X$.

To see the importance of taking the closure, choose for each satisfiable $x$ an arbitrary satisfying assignment $g(x)$. The map $(x,u)\mapsto(x,g(x),u)$ is continuous on the original set of points, since equality with any fixed formula can be tested in polynomial time. Suppose the map extends continuously to $X$. Then the value of $g(x)_{u_0}$ is a continuous $\{0,1\}$-valued function on a compact space, and hence is determined by a *fixed finite* collection of polynomial-time tests of the input and indices. Varying $u_0$ and fixing the remaining indices, we can compute the entire assignment in polynomial time.

We can in fact characterize polynomial-time solvability using only the ergodic measures of entropy zero of the two systems. Let $\mathcal E_0(X)$ denote the space of ergodic invariant probability measures of entropy zero on $X$, endowed with the weak topology. An elementary example of such a measure is obtained by repeating a finite sequence of questions periodically and placing equal mass at each point of the resulting orbit. Choosing a satisfying assignment and using it throughout the period gives a measure on $Y_R$ projecting to the original measure on $X$, i.e. a *lift* of the measure.

**[Theorem A](generalized-telic-problems/generalized-telic-problems.pdf#page=28) (special case).** A search problem $R$ with polynomially bounded solutions admits a polynomial-time selector if and only if

$$
\pi_*:\mathcal E_0(Y_R)\longrightarrow\mathcal E_0(X)
$$

admits a continuous right inverse.

Here a selector is a function $g$ satisfying $g(x)\in R(x)$ on the domain of the problem. There is no computability requirement on the right inverse. In particular, for the example of satisfiable formulas, the existence of such a right inverse is equivalent to $\mathsf P=\mathsf{NP}$. Indeed, given the polynomial-time algorithm, we need only check the assignment returned. Conversely, given a polynomial-time decision procedure we can successively fix the values of the variables, maintaining satisfiability at each step.

More generally, for two search problems on the same domain we obtain a one-to-one correspondence between polynomial-time transformations of solutions and continuous maps of the respective spaces of zero entropy ergodic measures preserving the input measure. We obtain analogous results for deterministic logarithmic space and logspace-uniform $\mathsf{NC}$. We can even recover the class of functions on words, up to isomorphism, from a single homeomorphism. It suffices to allow just [one change of question](generalized-telic-problems/generalized-telic-problems.pdf#page=29). The two constant questions at the ends of an orbit give its backward and forward limits.

### 2.2. Periodic orbits and decision problems

There is another quite natural dynamical system to associate to a Boolean formula. Simply cycle through all possible assignments, marking those satisfying the formula. Satisfiability is equivalent to the orbit of the counter visiting a marked point.

For the homeomorphism constructed from such counters in [Section 3](generalized-telic-problems/generalized-telic-problems.pdf#page=19) we compare the Hausdorff limits of periodic orbits with the chain components of the system. Recall that two chain recurrent points belong to the same chain component if each is accessible from the other by arbitrarily small perturbations at each iterate. We obtain the following equivalences ([Theorem 3.2](generalized-telic-problems/generalized-telic-problems.pdf#page=21)).

1. Every Hausdorff limit of periodic orbits is a chain component if and only if $\mathsf P=\mathsf{NP}$.
2. Every chain component is a Hausdorff limit of periodic orbits if and only if every disjoint pair of $\mathsf{NP}$ languages admits a polynomial-time separator.
3. No such limit properly contains another if and only if $\mathsf{NP}=\mathsf{coNP}$.

Thus the two inclusions one would have to establish to identify the collection of limits with the collection of chain components give rise to two different open problems in complexity theory.

Consider now the system of [Section 2.1](#21-associating-dynamical-systems-to-computational-problems) with at most one change of question. For each input word we adjoin the entire finite orbit of its counter before taking the closure. The two transformations, with and without this additional observation, may be defined on the same compact space with the same set of fixed points. Every invariant probability measure is supported on this set. On its complement the two transformations are conjugate. In [Theorem 4.3](generalized-telic-problems/generalized-telic-problems.pdf#page=33) we prove that they are conjugate on the whole space if and only if $\mathsf P=\mathsf{NP}$.

There are also unconditional examples. Even when relative entropy vanishes, the number of possible records of $k$ successive visits over one public input can grow as $k^{3/2}$, or as any rational power strictly between successive positive integers. We obtain a [dense hierarchy under truth-table reductions](generalized-telic-problems/generalized-telic-problems.pdf#page=24). Two languages are mutually reducible in this sense precisely when the corresponding motions with one change of question are conjugate. The hierarchy thus gives [infinitely many motions](generalized-telic-problems/generalized-telic-problems.pdf#page=35) with the same fixed points and conjugate restrictions to the complement, no two conjugate on the whole space.

### 2.3. Telic factors and the complexity of finding a solution

Suppose we retain some strings computed from a solution, together with all the information computable in polynomial time from the input and finite collections of these strings. We call the resulting system a [telic factor](generalized-telic-problems/generalized-telic-problems.pdf#page=18). For two such factors $A,B$ over $X$, we can perform tests on pairs of solutions prior to taking the closure, or take the closures separately and form the fiber product. We thus have a natural map

$$
A\otimes B\longrightarrow A\times_X B.
$$

For fixed $A$ the map is surjective for every $B$ if and only if the projection $A\to X$ is open ([Theorem C](generalized-telic-problems/generalized-telic-problems.pdf#page=58)). It is injective for every $B$ if and only if for each string retained in $A$ we can compute from the input a list of bounded cardinality containing every possible value of the string. In the latter case the relative topological entropy of $A$ over $X$ is zero, and otherwise it is infinite ([Theorem B](generalized-telic-problems/generalized-telic-problems.pdf#page=41)).

There is a considerable difference between finding a solution and producing a list containing all solutions. Adjoin to the satisfying assignments of each Boolean formula a distinguished symbol $*$, allowing this symbol as a solution even for unsatisfiable formulas. We have a trivial polynomial-time selector. Deciding whether there is a second solution is precisely the satisfiability problem, and already for a tautology in $n$ variables we have $2^n+1$ solutions.

To study the complexity of finding a single solution we allow ourselves to pass to any closed invariant subset of $Y_R$ projecting onto $X$. For polynomial-time verifiable relations we prove that a polynomial-time selector exists if and only if some such subset has finite relative topological entropy over $X$. In fact, we can compute in polynomial time a list of $k$ candidates including at least one solution on each input if and only if there is one such subset in which every periodic input measure has at most $k$ periodic lifts ([Theorem 6.2](generalized-telic-problems/generalized-telic-problems.pdf#page=47)).

### 2.4. The complexity of computing an orbit

Consider the doubling map $T(x)=2x\pmod 1$. Computing $T^n(x)$ amounts to determining which of the $2^n$ affine functions $2^nx-j$ to evaluate. With respect to Lebesgue measure the information required to specify the function is $n$ bits. Furthermore, by binary search we can determine the function in $n$ comparisons. The former assertion follows immediately from the lengths of the intervals of linearity, whereas in the latter we have made use of their ordering.

In [Theorem D](generalized-telic-problems/generalized-telic-problems.pdf#page=97) we relate the information required to specify a rule for computing the final position to the entropy of the system. For integral toral maps and for continuous rational piecewise affine maps of the plane we construct a single sequence of comparison trees attaining in the mean the entropy rate for every invariant measure. For a prescribed sequence of maps the entropy is taken conditional on this sequence. In higher dimensions we obtain the corresponding result for piecewise affine maps upon allowing guesses ([Theorem E](generalized-telic-problems/generalized-telic-problems.pdf#page=106)).

An additional difficulty arises if we require a continuous bound on the work performed at each point. Consider, for instance, the map of the triangle $0\leq v\leq u\leq 1$ into itself given by

$$
F(u,v)=\tfrac14\big(u,2\min\{v,u-v\}\big).
$$

Every orbit converges to the fixed point $(0,0)$. However, putting $s=v/u$ for $u>0$, we see that the induced map on slopes is precisely the tent map $s\mapsto 2\min\{s,1-s\}$ of Section 1.1. Consequently, in every neighborhood of the fixed point we require $2^n$ distinct linear maps to describe $F^n$. At the fixed point itself the additional cost is one comparison per iterate.

For a rational piecewise affine branched double cover of a square by itself with a single branch point, the supremum over invariant measures of the additional cost per iterate is $1/p$ if the branch point has least period $p$, and zero otherwise. Thus, by iterating a single point $l$ times we can determine this quantity to within $1/(l+1)$. Nevertheless, it is undecidable whether the quantity is zero, even with a fixed bound on the number of affine pieces ([Theorem 13.6](generalized-telic-problems/generalized-telic-problems.pdf#page=114)). In the family of [Corollary 13.7](generalized-telic-problems/generalized-telic-problems.pdf#page=116), deciding whether it is at least $1/m$ is $\mathsf P$-complete for $m$ written in unary and $\mathsf{EXPTIME}$-complete for $m$ written in binary.

## 3. Applications

### 3.1. Parallel SAT and P versus NP

Suppose a telic problem $A$ is polynomial-time truth-table reducible to a telic problem $B$. Given $k$ instances of $A$, apply the reduction to each of them and collect all the queries to $B$. Notice that each possible string of answers to these queries gives a single string of answers to the $k$ original instances. Thus a procedure for listing possibilities for the former gives one for the latter, without any increase in the cardinality of the list.

For fixed $k$ we can always write down all $2^k$ strings. The difficulty in applying such a procedure to a reduction is that even for a *single* instance of $A$ the number of queries to $B$ may grow with the length of the input. We were thus led to consider a single enumeration procedure working for every $k$ ([Section 1.2](applications/parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.pdf#page=2)).

Take $B=\mathsf{SAT}$. Given Boolean formulas $F_1,\ldots,F_k$, suppose we can produce in polynomial time a list of words containing

$$
(\mathsf{SAT}(F_1),\ldots,\mathsf{SAT}(F_k))\in\{0,1\}^k.
$$

We may assume that in each coordinate precisely half the words on the list give the correct answer. Indeed, simply adjoin the bitwise complement of each word and remove repetitions.

In [Theorem 1.1](applications/parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.pdf#page=1) we show how to use such a list procedure to find a satisfying assignment of a Boolean circuit or determine that none exists in deterministic polynomial time. As a consequence we obtain the equivalence

$$
\mathsf P=\mathsf{NP}
\quad\Longleftrightarrow\quad
\text{Parallel SAT answers are polynomially enumerable}
\quad\Longleftrightarrow\quad
\mathsf{FP}^{\mathsf{NP}}_{\parallel}
=\mathsf{FP}^{\mathsf{NP}[O(\log n)]}.
$$

The two classes on the right consist of string-valued functions computable in polynomial time with polynomially many parallel queries to an $\mathsf{NP}$ oracle and logarithmically many adaptive queries, respectively. For decision problems the corresponding equality is already known.

In passing from one instance of the search problem to the next we may have failed to eliminate a single satisfying assignment. The idea of the [proof of Theorem 1.1](applications/parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.pdf#page=3) is to decrease the number of bits required to *specify* a satisfying assignment. Representing an assignment by the coefficients of a polynomial $P$ over a finite field, we ask if there is a satisfying assignment for which $P(a)=b$. Notice that given $a,b$ and all but the constant coefficient of $P$, we can recover the constant coefficient. We choose a collection of such equations so that the index of an equation requires only $2\ell$ bits, whereas the coefficient it replaces requires $3\ell$ bits. We may then leave the choice of equation to the next search.

To obtain $\mathsf P=\mathsf{NP}$ it suffices even to rule out one word in polynomial time whenever $k\geq c\lceil\log_2(n+2)\rceil$, where $n$ is the maximum length of a formula and $c$ is a fixed positive integer. Replacing the logarithm by its $d$th power for any fixed positive integer $d$ yields a deterministic $2^{O(\log^d n)}$ time search algorithm and implies both $\mathsf{QP}=\mathsf{NQP}$ and $\mathsf{EXP}=\mathsf{NEXP}$. As a further application, if $\mathsf{SAT}$ is polynomial-time many-one reducible to a family of linear threshold gates, one for each input length, then $\mathsf P=\mathsf{NP}$ ([Theorem 1.2](applications/parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.pdf#page=2) and [Theorem 1.3](applications/parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.pdf#page=3)).

In [*Choosing a history*](applications/parallel-sat-and-p-vs-np/notes/orbit-names.pdf#page=11) we return to the dynamical interpretation of search. Suppose we cycle through the input variables of a satisfiable Boolean circuit, reading at each step the value of the variable in a satisfying assignment. If the only satisfying assignments are $01$ and $10$, either variable may be assigned the value one, although no assignment gives us $11$. Requiring a section of the telic projection to commute with the dynamics ensures that the same assignment is used throughout the orbit. We prove that there exists such a continuous section if and only if the answers to parallel $\mathsf{SAT}$ queries are polynomially enumerable.

The companion essay [*From orbit names to satisfying assignments*](applications/parallel-sat-and-p-vs-np/notes/orbit-names.pdf) also concerns the frequencies of the patterns obtained in [Theorem 3.3 of the general theory](generalized-telic-problems/generalized-telic-problems.pdf#page=22). Assuming $\mathsf P\ne\mathsf{NP}$ we obtain there all doubly infinite binary sequences in countably many columns over a single minimal system. For the coded visits considered in the companion we show that $\mathsf P\ne\mathsf{NP}$ is equivalent to the existence of a computable sequence of cycles along which, whenever the input measures converge, the joint measures converge to the product of the limiting input measure with independent fair bits in every column and at every time. Thus a sequence of periodic measures, each of entropy zero, gives rise in the limit to infinite relative entropy.

### 3.2. Average-case quantum circuit lower bounds for APP

In a reduction between the search problems of [Part III](#13-search-complexity-is-dynamical-complexity) we are required to answer each query made in the course of the search. The choice of a query may depend on all the preceding answers. A procedure which answers most queries correctly may fail on precisely those made by the search algorithm.

Consider, for instance, the word $w$ recording the visits of a point to a set at times $0,\ldots,t$. For $I\subseteq\{0,\ldots,t\}$ let $p(I)$ be the parity of the number of visits at times in $I$. Then

$$
w_i=p(I)+p(I\mathbin{\triangle}\{i\})\pmod 2.
$$

Choosing $I$ uniformly, we see that each of the two sets on the right is uniformly distributed. Thus if we can compute the parity with probability of error at most $\epsilon$ on a random subset, we can determine whether a visit occurs at *any prescribed time* with probability of error at most $2\epsilon$. This estimate is of little use when $\epsilon$ is close to $1/2$.

In [*Average-case quantum circuit lower bounds for APP*](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf) we consider a computation consisting of $t+1$ stages. Simply computing the first stage and guessing at all the others gives us an advantage of $1/(2(t+1))$ in predicting a bit at a uniformly chosen stage. We interpolate the tables of values through stage $t$ into a single polynomial $P_t$. An inverse polynomial advantage in predicting a random parity of the bits of its value at a random point allows us, with additional advice, to evaluate $P_t$ at *every* point ([Theorem 6.2](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf#page=17)). By [Proposition 4.1](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf#page=9) three such evaluations suffice to evaluate $P_{t+1}$.

At each stage we make a counting comparison which succeeds whenever a quantum circuit of the prescribed size and advice length evaluates the polynomial with bounded error at every point. Whenever the comparison succeeds we can approximate any given parity by a ratio of signed counts. Suppose now that the [first failed comparison](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf#page=18) occurs at stage $t+1$. We can still approximate the parities at stage $t$. A predictor for these same parities with the prescribed advantage would enable us to evaluate $P_{t+1}$ within the chosen bounds, contradicting the failure of the comparison.

**[Theorem 1.1](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf#page=2) (in part).** For every pair of positive integers $k,d$ there exists an integer $a\geq 2$ such that for every fixed integer $c\geq 2a$ there is a language $L$ in the counting class $\mathsf{APP}$ with the following property. Call a length $n$ hard if for every quantum circuit $C$ with at most $n^k$ gates and every advice state $\rho$ of at most $n^k$ qubits,

$$
\left|\Pr_{x\in\{0,1\}^n}[C(x,\rho)=L(x)]-\frac12\right|<n^{-d},
$$

where $x$ is chosen uniformly and $\rho$ is common to all inputs of length $n$. Then for every sufficiently large $m$, either $m$ is hard or every length in $[m^a,m^c]$ is hard.

The language may depend on $k$ and $d$. In [Theorem 1.2](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf#page=2), given any fixed rational $0<\eta<1$, we construct a language admitting input-independent quantum verification with one trusted classical bit per length. For some integer $c$ and every sufficiently large $u$, the interval $[u,u^c]$ contains an interval $[N,N+\lfloor N^{1-\eta}\rfloor]$ consisting entirely of hard lengths. The $\mathsf{APP}$ computation in both theorems requires no advice.

In [Section 10](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf#page=23) we return to the problem of predicting visits. At each hard length $n$ we construct a single periodic orbit of the shift on sequences of words of length $n$. We mark the positions at which the corresponding word belongs to the language. Suppose at each iterate we record the $j$th bit of the word at the origin for every positive integer $j$, recording zero for $j>n$. For each $n$ these observations determine the entire orbit and hence all the marks.

Choose a point uniformly on each of these periodic orbits. In every weak limit along hard lengths the marks are independent fair bits even conditional on the entire record of observations. This remains true upon adjoining the acceptance probabilities of the quantum circuits specified in Section 10. Adjoining the counting approximation gives relative entropy zero.

In [Section 9 of the general theory](generalized-telic-problems/generalized-telic-problems.pdf#page=74) we construct a related example with a public table for verifying proposed solutions and a unique short solution on each ordinary input. For a fixed polynomial bound on circuit size and advice we obtain an ergodic input measure of entropy zero for which *every* invariant lift has infinite relative entropy ([Corollary 9.5](generalized-telic-problems/generalized-telic-problems.pdf#page=83)).

### 3.3. Entropy rigidity for area-preserving surface diffeomorphisms

Let $f$ be a $C^\infty$ diffeomorphism of a closed connected surface $M$ preserving a smooth probability area $m$. Suppose $h=h_{\rm top}(f)>0$. We use natural logarithms throughout this subsection.

Our interest in the equality $h_m(f)=h$ arose in studying the search problems of [Section 1.4](#14-recovering-a-dynamical-system-from-the-complexity-of-search). Given $f^n(x)$ we can of course recover $x$ uniquely. Suppose, however, we specify $f^n(x)$ only to a given precision and are content to specify $x$ to the same precision.

Take a maximal $\eta$-separated set in $M$, where $\eta$ is of order $e^{-cn}$ and $c$ is sufficiently large. Assign each point to the nearest member of this set, resolving ties in a fixed order. For each cell $V$ of the resulting partition put

```math
d_V=\#\{U:f^n(U)\cap V\ne\varnothing\}.
```

Given that $f^n(x)\in V$, we have a list of $d_V$ possibilities for the cell containing $x$. In the [introduction](applications/entropy-rigidity/entropy-rigidity.pdf#page=5) we show that $d_V$ is comparable to $\|D_z f^{-n}\|$ for every $z\in V$. We obtain

$$
\lim_{n\to\infty}\frac1n\sum_V m(V)\log d_V=h_m(f),\qquad
\lim_{n\to\infty}\frac1n\log\left(\sum_V m(V)d_V\right)=h.
$$

Thus the geometric mean of the lengths of the lists grows at a rate given by the metric entropy, and the arithmetic mean at a rate given by the topological entropy. For a hyperbolic automorphism of the two-torus the inverse image of a small square in eigenvector coordinates is a rectangle whose long side is $e^{nh}$ times the side of the square. In this case the length of the list is of order $e^{nh}$ independently of the location of the square.

In [*Entropy rigidity for area-preserving surface diffeomorphisms*](applications/entropy-rigidity/entropy-rigidity.pdf) we prove that on the torus equality of the two growth rates implies smooth conjugacy to a hyperbolic toral automorphism. On an arbitrary closed surface we obtain the following characterization.

**[Theorem A](applications/entropy-rigidity/entropy-rigidity.pdf#page=2).** We have $h_m(f)=h$ if and only if there exists a finite invariant graph $\Gamma$ of saddle connections, possibly empty, such that on $M\setminus\Gamma$ there are flat area coordinates in which $f$ is of the form

$$
(x,y)\longmapsto (\pm e^h x+a,\ \pm e^{-h}y+b).
$$

The graph is uniquely determined. It consists of all saddle connections together with their endpoints. Here a saddle connection is an unstable branch of a periodic saddle which coincides with a stable branch of a periodic saddle, possibly the same one. Denoting by $\chi(P)$ the positive Lyapunov exponent of a vertex $P$ of $\Gamma$, we obtain the following expression for the Euler characteristic of $M$ ([Theorem B](applications/entropy-rigidity/entropy-rigidity.pdf#page=3)).

$$
\sum_{P\in\mathrm{Vert}(\Gamma)}\left(1-\frac{h}{\chi(P)}\right)=-\chi(M).
$$

In particular, on an orientable surface of genus $g\geq 2$ there are precisely $4g-4$ saddle connections. In genus two there are either three or four vertices. In [one family of examples](applications/entropy-rigidity/entropy-rigidity.pdf#page=73) the graph is a circle with four vertices, and the exponents at the sources and sinks of the graph are $h/t$ and $h/(1-t)$, respectively, for $0<t<1$. The affine system on the complement of the circle is the same throughout the family. A topological conjugacy must carry sources to sources and preserve their exponents ([Theorem C](applications/entropy-rigidity/entropy-rigidity.pdf#page=4)). Thus we obtain a continuum of pairwise topologically nonconjugate diffeomorphisms.

The difference between the two entropies also has an interpretation in terms of coding. Let $\mathcal R_n$ be the set of possible pairs of initial and terminal cells, and let $(I,J)$ be the pair obtained by choosing the initial point according to area. Then

$$
\log|\mathcal R_n|-H_m(I,J)=n(h-h_m(f))+o(n).
$$

Thus the saving obtained by making use of the frequencies of occurrence of the pairs in encoding them is sublinear precisely when area maximizes entropy. In fact, whenever the saving is sublinear it is bounded.

Choose three pairs from $\mathcal R_n$ independently and uniformly, and divide the probability that all three have the same second coordinate by the corresponding probability for three independent uniformly chosen cells. By [Theorem D](applications/entropy-rigidity/entropy-rigidity.pdf#page=6) and the [calculation following it](applications/entropy-rigidity/entropy-rigidity.pdf#page=7), the lower exponential growth rate of this quotient is zero if and only if $f$ is smoothly conjugate to a hyperbolic toral automorphism. Here we need no assumption that area maximizes entropy. For the genus two example with $t=1/2$ in [Section 14](applications/entropy-rigidity/entropy-rigidity.pdf#page=72), the quotient for two pairs is of order $n^2$, whereas for three pairs it is of order $ne^{hn}$.

Finally, suppose we wish to insert an intermediate observation $V$ between $U$ and $W$. It may very well happen that some orbit passes from $U$ to $V$ and some orbit from $V$ to $W$ in the prescribed times, without there being a single orbit making both transitions. Suppose area maximizes entropy. Given any saddle connection from $P$ to $Q$, put $\alpha=(1/\chi(P)+1/\chi(Q))^{-1}\geq h$. In [Section 14.3](applications/entropy-rigidity/entropy-rigidity.pdf#page=75) we choose the intermediate time and the initial cell so that the number of triples satisfying the two conditions separately is of order $e^{2\alpha n}$, whereas the number realized by orbits is of order $e^{\alpha n}$.

Suppose now we are given only the number of entries in each row and each column of $\mathcal R_n$ for each $n$, together with the positions of the cells. In [Section 14.4](applications/entropy-rigidity/entropy-rigidity.pdf#page=76) we show how to recover the graph $\Gamma$ from these data whenever area maximizes entropy.

## 4. Open problems

We mention three problems arising in the course of this work.

**1. Positive entropy and the complexity of search.** Let $f$ be a homeomorphism of a closed Riemannian manifold with positive topological entropy. Determine whether there necessarily exist an integer $C\geq 1$ and an $a>0$ such that

$$
\mathcal H(f^{Cn},n)\geq 2^{an}
$$

for infinitely many $n$. In [Part III](foundations/03-search-time/search-time.pdf#page=98) we obtain this conclusion if $f$ preserves a measure comparable to volume, if the manifold and metric are real analytic, or if $f^{-1}$ is Lipschitz.

**2. The choice of an input measure.** Suppose a verifiable relation admits no selector in one of the uniform complexity classes of [Section 2.1](#21-associating-dynamical-systems-to-computational-problems). Determine whether there exists an invariant input measure for which every invariant lift has positive relative entropy under the shift alone.

The difficulty here is in the order of the quantifiers. Having fixed a closed invariant subset of the space of solutions projecting onto the entire input space, we can find a measure exhibiting the obstruction. We would like to fix the input measure at the outset. The example of [Section 3.2](#32-average-case-quantum-circuit-lower-bounds-for-app) gives a result of this nature for a fixed polynomial bound on circuit size and advice.

**3. Exact evaluation of an orbit.** For continuous rational piecewise affine maps in dimensions greater than two, determine whether one can attain deterministically the rates obtained by allowing guesses.

Given the affine formula to apply in computing an iterate, we must still verify that the initial point lies in the region on which the formula applies. In the plane we can find the formula without increasing the asymptotic cost. The last two problems are discussed in [Section 14.1 of *Generalized telic problems in computation and dynamics*](generalized-telic-problems/generalized-telic-problems.pdf#page=120).

## 5. Focused editions, companion notes and Lean proofs

The parallel SAT paper is accompanied by an essay on its origins in telic theory and a short account of the proof. The quantum circuit and entropy rigidity archives contain focused editions of those papers, their LaTeX sources and companion notes.

| Paper | Companion |
| --- | --- |
| [Parallel SAT answers are polynomially enumerable exactly when P = NP](applications/parallel-sat-and-p-vs-np/) | [*From orbit names to satisfying assignments*](applications/parallel-sat-and-p-vs-np/notes/orbit-names.pdf) and a [short account of the proof](applications/parallel-sat-and-p-vs-np/notes/key-ideas.md) |
| [Average-case quantum circuit lower bounds for APP (ZIP)](applications/quantum-circuit-lower-bounds/quantum-circuit-lower-bounds-focused.zip) | *What can one bit tell us about a history?* |
| [Entropy rigidity for area-preserving surface diffeomorphisms (ZIP)](applications/entropy-rigidity/entropy-rigidity-focused.zip) | *Search and entropy rigidity* |

The [parallel SAT Lean proofs](applications/parallel-sat-and-p-vs-np/lean/README.md#correspondence) verify the reductions and query bounds in an oracle model. See the [axiom audit](applications/parallel-sat-and-p-vs-np/lean/AXIOM_AUDIT.md) and [verification guide](VERIFICATION.md#parallel-sat--how-much-can-the-list-get-wrong). The paper gives the circuit encodings and accounts for the time spent between queries. For [entropy rigidity](VERIFICATION.md#entropy-rigidity--what-happens-at-an-exceptional-vertex) we formalize individual steps and deductions from explicit hypotheses. The file `FORMALIZATION_NOTES.md` in the entropy rigidity archive identifies the geometric arguments supplying these hypotheses. In that archive `lean/README.md` describes the formalization and `lean/AXIOM_AUDIT.md` records the axioms used.
