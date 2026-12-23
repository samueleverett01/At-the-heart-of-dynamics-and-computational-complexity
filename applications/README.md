# Three applications of telic problems

[Project overview](../README.md) · [Generalized telic problems](../generalized-telic-problems/) · [Correspondences in computational and dynamical complexity](../foundations/) · [Lean proofs and audits](../VERIFICATION.md)

In studying reductions between telic problems we are led to consider the information about an orbit needed to solve a given problem. We give below three applications. The parallel SAT paper gives the argument directly, with the dynamical interpretation in a companion essay. The other two papers also have focused editions that present their arguments independently of the theory of telic problems.

| Paper | Manuscript | Additional material |
| --- | --- | --- |
| [Parallel SAT answers are polynomially enumerable exactly when P = NP](parallel-sat-and-p-vs-np/) | [PDF](parallel-sat-and-p-vs-np/parallel-sat-and-p-vs-np.pdf) | [Lean proofs](parallel-sat-and-p-vs-np/lean/) · [Companion essay](parallel-sat-and-p-vs-np/notes/orbit-names.pdf) |
| [Average-case quantum circuit lower bounds for APP](quantum-circuit-lower-bounds/) | [PDF](quantum-circuit-lower-bounds/quantum-circuit-lower-bounds.pdf) | [Focused paper and notes (ZIP)](quantum-circuit-lower-bounds/quantum-circuit-lower-bounds-focused.zip) |
| [Entropy rigidity for area-preserving surface diffeomorphisms](entropy-rigidity/) | [PDF](entropy-rigidity/entropy-rigidity.pdf) | [Focused paper and Lean proofs (ZIP)](entropy-rigidity/entropy-rigidity-focused.zip) |

In the first paper we consider a collection of Boolean formulas. By cycling through the assignments of each formula and recording whether the orbit visits the set of satisfying assignments, we obtain the string of answers to the corresponding SAT queries. We show that the existence of a polynomial-time procedure listing possibilities for this string, one of which is correct, is equivalent to $\mathsf P=\mathsf{NP}$. We describe how this problem arose in [*From orbit names to satisfying assignments*](parallel-sat-and-p-vs-np/notes/orbit-names.pdf).

In the second paper we are interested in the distinction between predicting the value of a computation at a randomly chosen stage and determining its value at a prescribed stage. We make use of this distinction in proving average-case lower bounds for quantum circuits with quantum advice. The [accompanying note](quantum-circuit-lower-bounds/README.md#focused-paper-and-notes) gives an example of the construction for a computation consisting of three stages.

In the third paper we suppose that the position of a point after $n$ iterates is given to a prescribed precision. We count the possible initial positions to the same precision. For the partitions considered in the paper the geometric and arithmetic means of this number grow at rates given by the metric and topological entropies, respectively. We characterize the area-preserving surface diffeomorphisms of positive topological entropy for which these rates agree. See also [*Search and entropy rigidity*](entropy-rigidity/README.md#focused-paper-and-lean-verification).
