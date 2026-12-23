# Enumerating parallel SAT answers and finding satisfying assignments

Given a collection of Boolean formulas, suppose we can produce in polynomial time a list of possibilities for the string of correct answers to the corresponding satisfiability questions. We may assume that precisely half of the strings on the list have a one in each coordinate. Indeed, we need only adjoin the bitwise complement of each string and remove repetitions.

In Theorem 1.1 we show how to make use of such an enumeration procedure to find a satisfying assignment of a Boolean circuit or determine that none exists in deterministic polynomial time. As a consequence we obtain

$$
\mathsf P=\mathsf{NP}\quad\Longleftrightarrow\quad
\mathsf{FP}^{\mathsf{NP}}_{\parallel}
=\mathsf{FP}^{\mathsf{NP}[O(\log n)]}.
$$

The two classes on the right consist of string-valued functions computable in polynomial time with polynomially many parallel queries and logarithmically many adaptive queries to an NP oracle, respectively.

## Reading the argument

[Read the paper](sat-enumeration.pdf) · [LaTeX source](sat-enumeration.tex) · [Theorem 1.1](sat-enumeration.pdf#page=1) · [Proof](sat-enumeration.pdf#page=4)

In [§1.2](sat-enumeration.pdf#page=2) we describe how the study of reductions between telic problems led us to consider a single enumeration procedure working for every number of queries. In [§6](sat-enumeration.pdf#page=15) we show that polynomial enumerability of the answers to parallel SAT queries is equivalent to the existence of a continuous section of the telic projection commuting with the dynamics. This last condition ensures that the coordinates read successively around an orbit belong to the same satisfying assignment.

The main step in the proof is given in Lemmas 2.1–2.3 and §2.4. We choose a collection of equations such that if the circuit is satisfiable, some satisfying assignment satisfies at least one of the equations. Specifying an equation by its index in this collection requires fewer bits than specifying the coefficient it determines. Thus we can decrease the number of variables **even if we have failed to eliminate a single satisfying assignment**.

In §3 we show how to enumerate the possible answers given a procedure excluding a single string. In §4 we obtain the equivalence of the first five hypotheses of Buhrman, Fortnow and Torenvliet and discuss the sixth. Section 5 concerns reductions to linear threshold gates and sparse sets.

## Focused paper and Lean verification

For a focused treatment using strictly classical language and techniques, see the [focused paper and Lean verification (ZIP)](sat-enumeration-focused.zip). Both editions use the same theorem and equation numbers.

- `focused/` contains the paper (`sat_enumeration.pdf`) and its LaTeX source.
- `lean/` contains the Lean verification of the reductions and query bounds in the oracle model. The guide in `lean/README.md` matches the statements in the paper to their proofs. The axiom audit covers 39 statements.
- `notes/` contains the companion essay *From orbit names to satisfying assignments*, its LaTeX source and a short account of the main ideas.

To follow the links from the notes to the expanded paper, extract the ZIP in this directory. The [verification guide](../../VERIFICATION.md#parallel-sat--how-much-can-the-list-get-wrong) describes the results on the search algorithm and gives [instructions for reproducing the audit](../../VERIFICATION.md#reproducing-the-audits).
