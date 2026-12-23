# Generalized telic problems in computation and dynamics

**Samuel Everett** · [Paper](generalized-telic-problems.pdf) · [LaTeX](generalized-telic-problems.tex) · [Project overview](../README.md)

A circuit has a value on every wire. An orbit has a position at every time. If we retain only the endpoints, we lose the intermediate values, the number of ways of filling them in and the cost of finding them. This paper studies what can be recovered once we specify the observations available to us.

## The definitions

Earlier drafts were called *Joint observations in computation and dynamics*. The term **telic factor** refers to what those drafts called a joint observation in the uniform theory.

| Name | Where | Meaning |
| --- | --- | --- |
| History | §2.3 | One assignment of values satisfying all local conditions at once. Shared sites carry the same value. |
| Generalized telic problem | Definition 2.2 | A family of histories with given data, requested data, permitted tests and a resource model. |
| Telic projection $Y_R\to X$ | Definition 2.3 | Forget the fixed answer and retain the public input and moving questions. |
| Telic factor $Y_{\mathcal D}$ | Definition 2.4 | Retain selected strings from an answer and close under allowed computations on finite tuples of them. A table lets a later question choose the index to read. |
| Telic product $A\otimes B$ | §2.13 | Pair answers over the same ordinary input and allow joint tests before completing the space of records. |

The ordinary fiber product $A\times_X B$ matches already completed records. The comparison from the telic product may miss a compatible pair, or several joint records may give the same pair. Theorems B and C separate the two issues.

## Reading by question

| If you are interested in… | Read | Main point |
| --- | --- | --- |
| Decisions and visits | §3, Theorem 3.2 and Proposition 3.4 | The two directions of the correspondence between periodic orbit limits and chain components have different computational meanings. |
| Growth below the entropy scale | [§§3.6–3.8](generalized-telic-problems.pdf#page=23), [Theorem 3.5](generalized-telic-problems.pdf#page=24) and [§4.11](generalized-telic-problems.pdf#page=38) | Polynomial growth of names and one list procedure for all tuple lengths give a dense hierarchy under truth-table reductions. |
| Recovering algorithms from orbits and laws | [§4](generalized-telic-problems.pdf#page=27), [Theorem A](generalized-telic-problems.pdf#page=28) | A single motion with one change of question determines the uniform functions on words. Over a fixed input space, maps of zero entropy ergodic laws recover uniform maps of answers. |
| Compatibility at fixed points | [§§4.5–4.7](generalized-telic-problems.pdf#page=31), Theorems [4.3](generalized-telic-problems.pdf#page=33) and [4.4](generalized-telic-problems.pdf#page=34) | Two motions are conjugate off the common fixed set. A compatible choice on both pieces exists exactly when $\mathsf P=\mathsf{NP}$. Allowing all sequences of questions changes the extension problem. |
| Degrees and conjugacy | [§4.8, Corollaries 4.5–4.6](generalized-telic-problems.pdf#page=35) | Mutual truth-table reducibility is equivalent to conjugacy. The hierarchy gives infinitely many pairwise failures of compatibility on one space. |
| Choosing one answer versus listing many | §§5–7, Theorems B and C | A constant list for a whole string, a selector for one valid solution and an exact enumeration of all solutions are different requirements. The last example in §7 compares them on one formula. |
| Randomized or quantum observations | §§8–10 | Record acceptance probabilities. With fixed circuit and advice bounds, §9 gives a setting where one input law forces infinite relative entropy in every lift. |
| Entropy and exact work | §§11–13, Theorems D–F | First measure the information in an endpoint rule. Then ask how many comparisons find it and what a continuous bound on the work costs near a boundary. |
| Open problems | §14 | A single input law for uniform search, and deterministic evaluation in higher dimensions. |

## Related results

In §§11–13 we ask how many comparisons are needed to evaluate an orbit exactly. In [§15 of Part III](../foundations/03-search-time/search-time.pdf#page=78) we ask how much a single description of an orbit can reduce the number of rank queries in many inverse searches.

The [application papers](../applications/) take three different routes from the theory. A periodic name suggests listing SAT answers. A table that can answer questions at any address suggests how to encode a computation for prediction. Two observations of a surface orbit suggest comparing the arithmetic and geometric means of the number of possible pasts.
