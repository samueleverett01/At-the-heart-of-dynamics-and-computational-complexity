# Parallel SAT · axiom audit

Lean reports the axioms used by 39 selected statements. The [statement map](README.md#correspondence) links the paper to the oracle model. The running-time and encoding arguments remain in the paper.

| Audited inputs | Version |
| --- | --- |
| [Lean](lean-toolchain) | `leanprover/lean4:v4.37.1` |
| [Mathlib revision](lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Source digest | `8c45bfdce96eecac3fbe6a0db7fc321774aa312a3563e582deb7dd922ef768c6` |

The source digest covers the 19 Lean files, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The output below comes from the [audit source](Audit.lean) after recompiling the project with prebuilt dependencies on 19 December 2026. To reproduce it from this directory, run

```sh
lake build
lake env lean Audit.lean
```

## Lean output

```text
'SatEnumeration.exists_isolating_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.card_occupiedCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.greedyCover_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.greedyCover_hits_of_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.searchLoop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.searchLoop_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.search_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.search_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.search_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.search_no_fallback' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.search_polynomial_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.Comp.run_mem_leaves' depends on axioms: [propext]
'SatEnumeration.Comp.length_leaves_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.fsatByQueries_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.certQ_ans_at_true_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.exists_matrix_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.ontoGreedy_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.enumByComparator_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.searchByComparator_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.searchByComparator_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.searchByComparator_quasipolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.selectorPattern_ne' depends on axioms: [propext]
'SatEnumeration.card_le_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.enum_of_comparator_on_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.comparator_of_short_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.forster_orthogonal_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.sum_chi_mul_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.card_feasible_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.exists_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.threshold_excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.search_of_threshold_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.score_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.score_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.disjunction_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.majority_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.sparse_disjunctive_excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.sparse_co_disjunctive_excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.sparse_majority_excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SatEnumeration.sparse_co_majority_excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
```
