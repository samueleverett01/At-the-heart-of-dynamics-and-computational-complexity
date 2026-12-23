# Parallel SAT answers are polynomially enumerable exactly when P = NP

[Paper](../parallel-sat-and-p-vs-np.pdf) · [Correspondence with the paper](#correspondence) · [Axiom audit](AXIOM_AUDIT.md) · [Verification guide](../../../VERIFICATION.md#parallel-sat--how-much-can-the-list-get-wrong)

We give proofs in Lean of the correctness of the reductions and of the bounds on the number and size of the queries made in the course of the reductions. For example, in Theorem 1.1 we suppose that on each query the list returned contains the string of correct answers. We impose no condition on the remaining entries. In particular, the lists returned upon repeating a query need not be the same.

## The oracle model

We identify a circuit on $m$ input bits with a Boolean function `D : ℕ → Bool` restricted to $x<2^m$. A question (`Question`) consists of a finite set of possible witnesses and a Boolean test of a witness. The answer is one if some witness passes the test and zero otherwise. Given a finite family `z` of such questions (`Batch`), we denote the string of answers by `z.truth`.

The condition `EnumValid z L` asserts that `z.truth` belongs to the list `L`. For a membership comparator we use the condition `CmpValidAt s z y`. If `z` consists of precisely $s$ questions we require that `y` differ from `z.truth`. For other cardinalities we impose no condition on `y`.

A computation `Comp Q A R` is a tree in which at each stage we either return a result of type `R` or make a query `q` of type `Q` and continue according to the reply of type `A q`. The assertion `Comp.Sound valid post c` means that for every sequence of replies satisfying `valid`, the queries, replies and result of the computation `c` satisfy `post`.

## Correspondence

In the following table we give the names of the declarations corresponding to the results of the paper.

| Paper | Lean | File |
|---|---|---|
| Lemma 2.1 (cells) | `exists_isolating_cell`, `card_occupiedCells` | [Cells.lean](SatEnumeration/Cells.lean) |
| Lemma 2.2 (greedy cover) | `greedyCover_hits`, `greedyCover_hits_of_exp` | [Cover.lean](SatEnumeration/Cover.lean) |
| Lemma 2.3, Section 2.4 (reduction of the number of variables) | `roundStep_*`, `stepCirc_decodes`, `stepCirc_complete`, `searchLoop_sound` | [Search.lean](SatEnumeration/Search.lean) |
| Proposition 2.4, query bounds | `searchLoop_resources`, `search_resources` | [Search.lean](SatEnumeration/Search.lean), [EnumToSearch.lean](SatEnumeration/EnumToSearch.lean) |
| Theorem 1.1, search given an enumeration procedure | `search_sound`, `search_correct`, `search_no_fallback`, `search_polynomial_lists` | [EnumToSearch.lean](SatEnumeration/EnumToSearch.lean), [Asymptotics.lean](SatEnumeration/Asymptotics.lean) |
| Theorem 1.1, query arguments | `Comp.length_leaves_le`, `Comp.run_mem_leaves`, `fsatByQueries_sound` | [Consequences.lean](SatEnumeration/Consequences.lean) |
| (3.1) count test | `certQ_sat`, `certQ_ans_at_true_count` | [Certificate.lean](SatEnumeration/Certificate.lean) |
| Lemma 3.1 (onto parities) | `exists_matrix_onto`, `ontoGreedy_onto` | [Onto.lean](SatEnumeration/Onto.lean) |
| Lemma 3.2 (prefix pruning) | `enumByComparator_sound` | [Prune.lean](SatEnumeration/Prune.lean) |
| Theorem 1.2, search given a membership comparator | `searchByComparator_sound`, `searchByComparator_correct`, `searchByComparator_quasipolynomial` | [ComparatorToSearch.lean](SatEnumeration/ComparatorToSearch.lean), [Asymptotics.lean](SatEnumeration/Asymptotics.lean) |
| Theorem 4.1, (2) ⇒ (3) | `selectorPattern_ne` | [Consequences.lean](SatEnumeration/Consequences.lean) |
| Theorem 4.1, (3) ⇒ (4) | `card_le_of_avoiding`, `avoiding_spec`, `sum_choose_le_pow`, `enum_of_comparator_on_targets` | [Sauer.lean](SatEnumeration/Sauer.lean), [Consequences.lean](SatEnumeration/Consequences.lean) |
| Theorem 4.1, (4) ⇒ (5) | `comparator_of_short_list` | [Consequences.lean](SatEnumeration/Consequences.lean) |
| Theorem 4.1, (5) ⇒ (1) | `searchByComparator_quasipolynomial` with `d = 1` | [Asymptotics.lean](SatEnumeration/Asymptotics.lean) |
| Lemma 5.1 (orthogonal patterns) | `forster_orthogonal_columns` | [Forster.lean](SatEnumeration/Forster.lean) |
| Theorem 1.3, threshold assertion | `sum_chi_mul_chi`, `card_feasible_le`, `exists_margin`, `threshold_excludes`, `search_of_threshold_gate` | [Threshold.lean](SatEnumeration/Threshold.lean), [ThresholdToSearch.lean](SatEnumeration/ThresholdToSearch.lean) |
| Theorem 1.3, sparse assertion | `score_eq_dot`, `score_bounds`, `disjunction_iff`, `majority_iff`, `sparse_*_excludes` | [Sparse.lean](SatEnumeration/Sparse.lean), [SparseGate.lean](SatEnumeration/SparseGate.lean) |

## Bounds on the number of queries

Put $\ell=L(n)=\lceil\log_2(n+2)\rceil$, $B=2^\ell$ and $t=B^2$. As in the paper we use the field of cardinality $2^{3\ell}$.

For a circuit on $m\leq n$ input bits, `search_sound` asserts that given valid replies we obtain a satisfying assignment or determine correctly that none exists. In `search_resources` we bound the number of queries independently of the validity of the replies. We submit at most $\lfloor m/L(n)\rfloor\leq n$ families of questions, each consisting of $B^6(m'+1)$ questions for some $m'\leq m$. If the construction of the cover fails and we resort to exhaustive search, some list has cardinality $H$ satisfying $H\geq e^{B/2}$ and $2^n\leq H^2$. In `search_polynomial_lists` we show that for any fixed bound $(N+1)^a$ on the length of a list returned on $N$ questions this case does not arise for sufficiently large $n$.

For fixed $c,d$ and all sufficiently large $n$, `searchByComparator_quasipolynomial` gives a correct search making at most

$$
2^{15L(n)+2cL(n)^d}
$$

comparisons, each on precisely $cL(n)^d$ questions, with no failure of the construction of the cover. In Section 3.3 of the paper we use the polynomial bound on formula lengths to choose the constant $C$ in $s=CL(n)^d$. In Lean questions have no prescribed encoding length, and we prove the bound for any fixed choice of $C$, denoted by `c`.

In `search_of_threshold_gate` we suppose that the parity questions associated to each family of $s$ questions are classified by one real threshold function per length and that $(s+1)D^2<2^s$. We prove the correctness of the search using the comparator defined from the feature map alone.

## Relation to the proofs in the paper

In Lemma 5.1 the hypothesis $H\geq 1$ corresponds to `[Nonempty ι]`. In the application the zero mask is included among the $2^s$ rows. In both proofs we perturb the weights. In the paper we use a minimizer and a matrix exponential. In Lean we work with values arbitrarily close to the infimum of a scale-invariant functional and use a rank-one perturbation.

The length labels in Section 5 range over an arbitrary finite set in Lean. In the case of majority reductions we group the features according to the number $k$ of queries and include a bias for each $k$. In the paper we encode $k$ in unary to subtract $k/2$ from the normalized score. Both constructions give the same test with polynomially many features. In `sparse_*_excludes` we use $4psr<q$, a slightly weaker hypothesis than $4ps(r+1)<q$.

We account in the paper for the time spent between queries, including the verification of assignments, the construction of a cover and of the next circuit, and the final search on at most $q=B^3$ inputs. The encodings of formulas and circuits, the bounds on formula lengths involving $p,p_0,P$ and the gate counts of Proposition 2.4 are also given in the paper. In Lemma 3.1 the formal construction sums over all possibilities. We give the polynomial-time computation of the conditional averages in the paper, as well as the polynomial-time solution of the linear systems of Section 5.

The formalization does not include the equalities of complexity classes in Theorems 1.1 and 1.2, the padding argument for $\mathsf{NTIME}(T)$, the implications quoted from the literature or the implication (1) $\Rightarrow$ (2) of Theorem 4.1.

## Building the project and reproducing the audit

We use Lean 4 and Mathlib, both of version `v4.37.1`. The 17 modules contain no `sorry` and introduce no additional axioms. With Elan installed, run the following commands in this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command lists the axioms used in the proofs of 39 statements. In each case the list is a subset of `propext`, `Classical.choice` and `Quot.sound`.
