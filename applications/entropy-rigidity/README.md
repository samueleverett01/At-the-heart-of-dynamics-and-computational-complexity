# Entropy rigidity for area-preserving surface diffeomorphisms

Let $f$ be a $C^\infty$ diffeomorphism of a closed connected surface preserving a smooth probability area $m$. Suppose the topological entropy $h$ of $f$ is positive. We characterize the maps for which $h_m(f)=h$.

For instance, let $f$ be a hyperbolic automorphism of the torus. If $\lambda$ is the eigenvalue of larger modulus, both entropies are $\log|\lambda|$. On the torus we prove a converse. If area maximizes entropy, a smooth change of coordinates carries $f$ to a hyperbolic toral automorphism.

On an orientable surface of genus two, if area maximizes entropy there are precisely four saddle connections. Upon removing these connections and their endpoints we have smooth area coordinates in which $f$ is affine with expansion and contraction factors $e^h$ and $e^{-h}$. The positive Lyapunov exponents at the endpoints need not be the same. In [§14](entropy-rigidity.pdf#page=72) we give a family of examples in which we vary these exponents while keeping the affine map on the complement fixed.

## Reading the argument

[Read the paper](entropy-rigidity.pdf) · [LaTeX source](entropy-rigidity.tex) · [Theorem A](entropy-rigidity.pdf#page=2) · [Theorem B](entropy-rigidity.pdf#page=3) · [Theorem C](entropy-rigidity.pdf#page=4) · [Theorem D](entropy-rigidity.pdf#page=6)

Our interest in this equality arose in studying [telic problems coming from dynamical systems](../../foundations/03-search-time/search-time.pdf). Given the cell containing $f^n x$, we count the possible cells containing $x$. For the partitions constructed in the [introduction](entropy-rigidity.pdf#page=5), the geometric and arithmetic means of this count with respect to area grow at rates $h_m(f)$ and $h$, respectively.

In §§2–7 we construct the flat coordinates. In §§8–11 we relate the exponents at the vertices of the graph of saddle connections to the topology of the surface. In §§12–14 we study the moments of the derivative and return to the search problem. [§14.3](entropy-rigidity.pdf#page=75) shows that even when both endpoint cells are prescribed there can be exponentially many possibilities for the intermediate cell. In [§14.4](entropy-rigidity.pdf#page=76) we recover the graph itself when area maximizes entropy, knowing only the positions of the cells and the numbers of possibilities in the two directions of time.

## Focused paper and Lean verification

For a focused treatment using strictly classical language and techniques of smooth dynamics, see the [focused paper and Lean verification (ZIP)](entropy-rigidity-focused.zip). Both editions use the same theorem and equation numbers.

- `focused/combined.pdf` and `focused/combined.tex` are the original paper and its LaTeX source.
- `lean/` contains the Lean proofs of individual steps and deductions from explicit hypotheses. [§1.6](entropy-rigidity.pdf#page=10) gives examples. The guide `FORMALIZATION_NOTES.md` matches the hypotheses to the surface arguments in the focused source. See also `lean/README.md` and `lean/AXIOM_AUDIT.md`.
- `notes/` contains the companion *Search and entropy rigidity* and its LaTeX source.

Extract the ZIP in this directory to follow the links back to the paper. The [verification guide](../../VERIFICATION.md#entropy-rigidity--what-happens-at-an-exceptional-vertex) gives two examples from Theorems A and D and [instructions for reproducing the audit](../../VERIFICATION.md#reproducing-the-audits).
