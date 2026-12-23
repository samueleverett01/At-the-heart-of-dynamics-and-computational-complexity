# Generalized telic problems in computation and dynamics

**Samuel Everett** · [Paper](generalized-telic-problems.pdf) · [LaTeX source](generalized-telic-problems.tex) · [Project overview](../README.md)

Consider a Boolean circuit and an assignment of values to its input variables. To specify the computation we may assign a value to each wire of the circuit, requiring at each gate that the values assigned to the incoming and outgoing wires satisfy the condition imposed by the gate. Similarly, given a map $T$ and an initial condition $x_0$, we may specify the first $n$ iterates of $x_0$ by requiring that $x_{i+1}=T(x_i)$ for $0\leq i<n$.

In Section 2.3 we refer to an assignment satisfying all the prescribed conditions as a *history*. In specifying a generalized telic problem we indicate which of the values in a history are given, which we wish to determine, the tests we are allowed to perform and the computational resources at our disposal (Definition 2.2).

## The dynamical system associated to a search problem

Suppose we are given a satisfiable Boolean formula $x$ and wish to find a satisfying assignment $y$. At each iterate we specify the index of a variable and read its value in $y$. It is important here that we use the same $y$ throughout the orbit. For instance, if the only satisfying assignments are $01$ and $10$, we may assign either variable the value one, although we cannot assign both variables this value.

Let $u$ be the doubly infinite sequence of indices. We identify $(x,y,u)$ with the sequence of outcomes of all polynomial-time tests of $x,y$ and finitely many coordinates of $u$, and take the closure in the product topology. In the notation of [Definition 2.3](generalized-telic-problems.pdf#page=17) we obtain a space $Y_R$, where $R(x)$ is the set of satisfying assignments of $x$. Omitting $y$ in the foregoing construction gives a space $X$ and a projection $\pi:Y_R\to X$.

In [Section 4](generalized-telic-problems.pdf#page=27) we study the maps between the systems so obtained. Denote by $\mathcal E_0(X)$ the space of ergodic invariant probability measures of entropy zero on $X$. By [Theorem A](generalized-telic-problems.pdf#page=28), for a search problem $R$ with polynomially bounded solutions, we can choose a solution in polynomial time if and only if the map

$$
\pi_*:\mathcal E_0(Y_R)\longrightarrow\mathcal E_0(X)
$$

admits a continuous right inverse. More generally, we recover polynomial-time transformations of solutions from continuous maps of the corresponding spaces of measures preserving the input measure.

## Periodic orbits and decision problems

We may also associate to $x$ a periodic orbit by cycling through all assignments and recording the times at which the assignment satisfies $x$. For the system constructed in Section 3 we compare the Hausdorff limits of periodic orbits with the chain components. In [Theorem 3.2](generalized-telic-problems.pdf#page=21) we show that every such limit is a chain component if and only if $\mathsf P=\mathsf{NP}$. The converse inclusion holds if and only if every disjoint pair of $\mathsf{NP}$ languages admits a polynomial-time separator. See also Proposition 3.4.

In [Sections 3.6–3.8](generalized-telic-problems.pdf#page=23) we consider the number of possible words recording $k$ successive visits. Even when the relative entropy is zero this number may grow, for instance, as $k^{3/2}$. By considering a single procedure enumerating the possible words for all $k$ we obtain a dense hierarchy under truth-table reductions ([Theorem 3.5](generalized-telic-problems.pdf#page=24) and [Section 4.11](generalized-telic-problems.pdf#page=38)).

In [Sections 4.5–4.7](generalized-telic-problems.pdf#page=31) we construct two homeomorphisms of the same space having the same fixed points and conjugate restrictions to the complement of the fixed points. When we allow at most one change of question, the two homeomorphisms are conjugate on the whole space if and only if $\mathsf P=\mathsf{NP}$ ([Theorem 4.3](generalized-telic-problems.pdf#page=33)). In [Theorem 4.4](generalized-telic-problems.pdf#page=34) we allow arbitrary sequences of questions. The correspondence between mutual truth-table reducibility and conjugacy gives infinitely many examples on one space, no two of which are conjugate ([Corollaries 4.5 and 4.6](generalized-telic-problems.pdf#page=35)).

## Telic factors

Suppose we retain certain strings computed from a solution, together with the results of polynomial-time computations on the input and finite collections of these strings. We call the resulting system a [telic factor](generalized-telic-problems.pdf#page=18) (Definition 2.4). In earlier drafts of the paper, entitled *Joint observations in computation and dynamics*, we used the term *joint observation* for a telic factor in the uniform theory.

Given two such factors $A,B$ over $X$, we may perform tests on pairs of solutions before taking the closure, or take the closures separately and form the fiber product. In Section 2.13 we thus obtain a map

$$
A\otimes B\longrightarrow A\times_X B.
$$

For fixed $A$ this map is injective for every $B$ if and only if for each string retained in $A$ we can compute in polynomial time a list of bounded cardinality containing all its possible values ([Theorem B](generalized-telic-problems.pdf#page=41)). It is surjective for every $B$ if and only if the projection $A\to X$ is open ([Theorem C](generalized-telic-problems.pdf#page=58)). In Sections 5–7 we compare the problem of finding one solution with those of listing a bounded number of possibilities and enumerating all solutions.

## Further results

In Sections 8–10 we allow randomized and quantum tests and record their acceptance probabilities. For fixed polynomial bounds on circuit size and advice, we construct an ergodic input measure of entropy zero for which every invariant lift has infinite relative entropy ([Corollary 9.5](generalized-telic-problems.pdf#page=83)).

In Sections 11–13 we study the number of comparisons required to compute an iterate exactly. For example, for the doubling map of the circle we must determine which of the $2^n$ functions $2^nx-j$ to use in computing the $n$th iterate. With respect to Lebesgue measure we require $n$ bits to specify the function. Since the intervals on which the functions are used are ordered, binary search gives an algorithm making $n$ comparisons. In Theorems D–F we relate these two quantities to entropy and consider the additional cost of requiring a continuous bound on the number of comparisons. In Section 14 we give open problems concerning the choice of an input measure and deterministic evaluation in higher dimensions.

The related problem of specifying an orbit for use in several inverse searches is considered in [Section 15 of Part III](../foundations/03-search-time/search-time.pdf#page=78). We give three further [applications](../applications/) to parallel SAT queries, quantum circuit lower bounds and entropy rigidity for surface diffeomorphisms.
