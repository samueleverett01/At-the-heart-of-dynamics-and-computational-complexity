import SatEnumeration

/-!
Axiom audit of the headline statements.  Run with `lake env lean Audit.lean` after `lake build`.
Every line should report only `propext`, `Classical.choice` and `Quot.sound`.
-/

open SatEnumeration

-- Section 2 / Theorem 1.1
#print axioms exists_isolating_cell
#print axioms card_occupiedCells
#print axioms greedyCover_hits
#print axioms greedyCover_hits_of_exp
#print axioms searchLoop_sound
#print axioms searchLoop_resources
#print axioms search_sound
#print axioms search_resources
#print axioms search_correct
#print axioms search_no_fallback
#print axioms search_polynomial_lists
#print axioms Comp.run_mem_leaves
#print axioms Comp.length_leaves_le
#print axioms fsatByQueries_sound

-- Section 3 / Theorem 1.2
#print axioms certQ_ans_at_true_count
#print axioms exists_matrix_onto
#print axioms ontoGreedy_onto
#print axioms enumByComparator_sound
#print axioms searchByComparator_sound
#print axioms searchByComparator_correct
#print axioms searchByComparator_quasipolynomial

-- Section 4
#print axioms selectorPattern_ne
#print axioms card_le_of_avoiding
#print axioms enum_of_comparator_on_targets
#print axioms comparator_of_short_list

-- Section 5 / Theorem 1.3
#print axioms forster_orthogonal_columns
#print axioms sum_chi_mul_chi
#print axioms card_feasible_le
#print axioms exists_margin
#print axioms threshold_excludes
#print axioms search_of_threshold_gate
#print axioms score_eq_dot
#print axioms score_bounds
#print axioms disjunction_iff
#print axioms majority_iff
#print axioms sparse_disjunctive_excludes
#print axioms sparse_co_disjunctive_excludes
#print axioms sparse_majority_excludes
#print axioms sparse_co_majority_excludes
