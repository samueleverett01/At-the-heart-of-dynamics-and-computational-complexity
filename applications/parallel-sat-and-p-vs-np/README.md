# Parallel SAT answers are polynomially enumerable exactly when P = NP

[Paper](parallel-sat-and-p-vs-np.pdf) · [LaTeX source](parallel-sat-and-p-vs-np.tex) · [Lean proofs](lean/README.md#correspondence) · [Axiom audit](lean/AXIOM_AUDIT.md) · [Companion essay](notes/orbit-names.pdf)

Given Boolean formulas $F_1,\ldots,F_k$, put

$$
\mathsf{FSAT}(F_1,\ldots,F_k)=(\mathsf{SAT}(F_1),\ldots,\mathsf{SAT}(F_k)),
$$

where $\mathsf{SAT}(F_i)$ is one or zero according as $F_i$ is satisfiable or unsatisfiable. We wish to produce a list of binary strings of length $k$ containing the string of correct answers. For each fixed $k$ we need only write down all $2^k$ strings. We shall say $\mathsf{FSAT}$ is *polynomially enumerable* if there is a single deterministic Turing machine solving the problem for every $k$ in time polynomial in the length of the input.

Notice that we need not be able to distinguish the correct string from the others. We may even assume that in each coordinate precisely half the strings give the correct answer. Indeed, we need only adjoin the bitwise complement of each string and remove repetitions.

**[Theorem 1.1](parallel-sat-and-p-vs-np.pdf#page=1).** Suppose $\mathsf{FSAT}$ is polynomially enumerable. Then, given a Boolean circuit $C$, we can in deterministic polynomial time find an $x$ for which $C(x)=1$, or determine that no such $x$ exists. In particular,

$$
\mathsf P=\mathsf{NP}
\quad\Longleftrightarrow\quad
\mathsf{FSAT}\text{ is polynomially enumerable}
\quad\Longleftrightarrow\quad
\mathsf{FP}^{\mathsf{NP}}_{\parallel}
=\mathsf{FP}^{\mathsf{NP}[O(\log n)]}.
$$

The two classes on the right consist of string-valued functions computable in polynomial time with polynomially many parallel queries and logarithmically many adaptive queries to an $\mathsf{NP}$ oracle, respectively. The equivalence of the last two assertions is due to Beigel. Our contribution is the polynomial-time search algorithm of Section 2.

## Proof of Theorem 1.1

Suppose the satisfying assignments are $01$ and $10$. Asking whether each bit can be one gives the answer $11$, which fails to satisfy the circuit. In [Section 1.2](parallel-sat-and-p-vs-np.pdf#page=2) we explain how to ask these questions within smaller sets of assignments. A set containing a single solution lets us read off its bits. If this fails and the circuit is satisfiable, [Lemma 2.1](parallel-sat-and-p-vs-np.pdf#page=3) guarantees that many of the sets contain solutions.

We regard the blocks of an assignment $x$ as the coefficients of a polynomial $P_x$ over a finite field. Each set is given by an equation $P_x(a)=v$. In [Section 2.3](parallel-sat-and-p-vs-np.pdf#page=4) we choose a short list of equations, at least one of which holds for some solution if one exists. We may leave the choice of equation to the next search.

Let $n$ be the length of the original circuit and put $\ell=\lceil\log_2(n+2)\rceil$. In [Section 2.4](parallel-sat-and-p-vs-np.pdf#page=5) we use $2\ell$ bits to specify an equation on the list. Given the other coefficients, the equation determines the $3\ell$ bits of the constant coefficient. Thus we save $\ell$ bits even if every solution remains. We bound the runtime in [Section 2.5](parallel-sat-and-p-vs-np.pdf#page=5) and complete the proof in [Section 2.6](parallel-sat-and-p-vs-np.pdf#page=6).

## Further results

In [Theorem 1.2](parallel-sat-and-p-vs-np.pdf#page=2) we show that to obtain $\mathsf P=\mathsf{NP}$ it suffices to rule out in polynomial time a single one of the $2^k$ strings whenever $k\geq c\lceil\log_2(n+2)\rceil$, where $n$ is the maximum length of a formula and $c$ is a fixed positive integer. [Section 3](parallel-sat-and-p-vs-np.pdf#page=7) also treats the case of a fixed power of the logarithm.

[Theorem 4.1](parallel-sat-and-p-vs-np.pdf#page=9) gives the equivalence of the first five hypotheses of Buhrman, Fortnow and Torenvliet. In [Theorem 1.3](parallel-sat-and-p-vs-np.pdf#page=3) we obtain $\mathsf P=\mathsf{NP}$ from a polynomial-time many-one reduction of $\mathsf{SAT}$ to linear threshold gates, one for each input length. [Section 5](parallel-sat-and-p-vs-np.pdf#page=10) gives the proof and the application to sparse hard sets.

## Telic problems and the search algorithm

In [*From orbit names to satisfying assignments*](notes/orbit-names.pdf) we describe how the question arose in studying reductions between telic problems. [Choosing a history](notes/orbit-names.pdf#page=11) proves that $\mathsf{FSAT}$ is polynomially enumerable if and only if the telic projection admits a continuous section commuting with the dynamics. This condition ensures that successive bits read along an orbit belong to the same satisfying assignment.

[Short account of the proof](notes/key-ideas.md) · [Essay source](notes/orbit-names.tex) · [Laws of periodic visits](notes/orbit-names.pdf#page=14)

## Lean verification

The [Lean project](lean/) formalizes the reductions and query bounds in an oracle model. The paper supplies the circuit encodings, the runtime analysis between queries and the complexity-class arguments. The [statement map](lean/README.md#correspondence) identifies the Lean declarations for each result. See the [audit of 39 statements](lean/AXIOM_AUDIT.md), the [build instructions](lean/README.md#building-the-project-and-reproducing-the-audit) and the [worked examples](../../VERIFICATION.md#parallel-sat--how-much-can-the-list-get-wrong).
