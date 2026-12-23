# Entropy rigidity for area-preserving surface diffeomorphisms

[Paper](entropy-rigidity.pdf) · [LaTeX source](entropy-rigidity.tex) · [Focused paper and Lean verification (ZIP)](entropy-rigidity-focused.zip)

Let $f$ be a $C^\infty$ diffeomorphism of a closed connected surface $M$ preserving a smooth probability area $m$. Suppose the topological entropy $h$ of $f$ is positive. We are interested in characterizing the diffeomorphisms for which $h_m(f)=h$.

Consider, for instance, a hyperbolic automorphism of the two-torus. Denoting by $\lambda$ the eigenvalue of larger modulus, we have $h_m(f)=h=\log|\lambda|$. On the torus we prove a converse. If area maximizes entropy, $f$ is smoothly conjugate to a hyperbolic toral automorphism.

## The graph of saddle connections

We call an unstable branch of a periodic saddle which coincides with a stable branch of a periodic saddle a *saddle connection*. The two saddles may coincide.

**[Theorem A](entropy-rigidity.pdf#page=2).** We have $h_m(f)=h$ if and only if there exists a finite invariant graph $\Gamma$ of saddle connections, possibly empty, such that on $M\setminus\Gamma$ there are flat area coordinates in which $f$ is of the form

$$
(x,y)\longmapsto (\pm e^h x+a,\ \pm e^{-h}y+b).
$$

The graph consists of all the saddle connections of $f$ together with their endpoints. In Sections 2–7 we construct the flat coordinates. In Sections 8–11 we relate the Lyapunov exponents at the vertices of $\Gamma$ to the Euler characteristic of $M$.

For example, on an orientable surface of genus two, if area maximizes entropy there are precisely four saddle connections ([Theorem B](entropy-rigidity.pdf#page=3)). In [Section 14](entropy-rigidity.pdf#page=72) we construct a family of such diffeomorphisms for which the affine map on the complement of the graph is fixed, whereas the positive Lyapunov exponents at the vertices vary. By [Theorem C](entropy-rigidity.pdf#page=4) we thus obtain a continuum of pairwise topologically nonconjugate diffeomorphisms.

## The number of possible initial conditions at a given precision

Our interest in the equality of the two entropies arose in studying the [search problems of Part III](../../foundations/03-search-time/search-time.pdf). Suppose we are given the cell $V$ of a partition containing $f^n(x)$ and wish to determine the cell containing $x$. There are

```math
d_V=\#\{U:f^n(U)\cap V\ne\varnothing\}
```

possibilities. For the sequence of partitions constructed in the [introduction](entropy-rigidity.pdf#page=5) the exponential growth rates of the geometric and arithmetic means of $d_V$ with respect to area are $h_m(f)$ and $h$, respectively. Thus area maximizes entropy precisely when the two means have the same exponential growth rate.

In [Theorem D](entropy-rigidity.pdf#page=6) and Sections 12–14 we study the moments of the norm of the derivative and their relation to the numbers $d_V$. In [Section 14.3](entropy-rigidity.pdf#page=75) we show that even upon specifying both the initial and terminal cells there can be exponentially many possibilities for an intermediate cell. Suppose now that for each $n$ we know the positions of the cells and the number of possibilities for each cell in both directions of time. In [Section 14.4](entropy-rigidity.pdf#page=76) we show how to recover $\Gamma$ from these data whenever area maximizes entropy.

## Focused paper and Lean verification

In the focused edition we give the argument independently of the theory of telic problems. The theorem and equation numbers agree in the two versions. The directory `focused/` contains the paper `combined.pdf` and its LaTeX source. The directory `notes/` contains the accompanying essay *Search and entropy rigidity* and its source.

In [Section 1.6](entropy-rigidity.pdf#page=10) we give examples of the arguments formalized in Lean. In `FORMALIZATION_NOTES.md` we indicate where in the focused paper we establish the geometric hypotheses used in these arguments. The files `lean/README.md` and `lean/AXIOM_AUDIT.md` describe the formalization and the results of the axiom audit.

To follow the links to the expanded paper, extract the archive in this directory. The [verification guide](../../VERIFICATION.md#entropy-rigidity--what-happens-at-an-exceptional-vertex) gives examples from Theorems A and D and [instructions for reproducing the audit](../../VERIFICATION.md#reproducing-the-audits).
