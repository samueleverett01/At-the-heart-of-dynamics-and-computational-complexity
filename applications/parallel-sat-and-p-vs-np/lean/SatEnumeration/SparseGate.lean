import SatEnumeration.Sparse
import SatEnumeration.Threshold

/-!
# Theorem 1.3, sparse assertion: majority and disjunctive reductions to a sparse set

A majority or disjunctive reduction to a sparse set makes the parity questions `Q_{h,a}` of a
batch threshold functions of feature vectors that depend only on the queries: the score `W` is a
linear form in the unary cell counts, with weights that depend only on the sparse set
(`score_eq_dot`), and acceptance is a strict threshold test on `W` (`disjunction_iff`,
`majority_iff` and their complements).  The exclusion theorem for one threshold gate therefore
applies.

The number of queries plays the role of the "length": the threshold of the majority test depends
on it, and vectors for different numbers of queries are placed in separate blocks.  (The paper
instead appends the number of queries in unary to the features; both give a polynomial dimension.)
-/

namespace SatEnumeration

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The feature vector of a list of queries, with real entries. -/
noncomputable def realFeature (p : ℕ) (queries : List (List Bool)) : F × F × Fin p → ℝ :=
  fun idx => (feature F p queries idx : ℝ)

/-- The points assigned to the parity questions: the feature vector of the queries, in the block
of the number of queries. -/
noncomputable def sparsePoints (z : Batch) (p : ℕ) (queries : ℕ → (z.ι → Bool) → List (List Bool))
    (hp : ∀ h a, (queries h a).length ≤ p) :
    ℕ → (z.ι → Bool) → Fin (p + 1) × Option (F × F × Fin p) → ℝ :=
  fun h a => blockFeature (⟨(queries h a).length, Nat.lt_succ_of_le (hp h a)⟩ : Fin (p + 1))
    (realFeature F p (queries h a))

/-- A threshold test on the score, with a threshold depending on the number of queries, excludes
an answer vector. -/
theorem sparse_gate_excludes (z : Batch) (p : ℕ) (S : Finset (List Bool))
    (queries : ℕ → (z.ι → Bool) → List (List Bool)) (hp : ∀ h a, (queries h a).length ≤ p)
    (sign : ℝ) (θ : Fin (p + 1) → ℝ)
    (hthr : ∀ h a, (parityQ z h a).Sat ↔
      θ ⟨(queries h a).length, Nat.lt_succ_of_le (hp h a)⟩ <
        sign * (score F (queries h a) S : ℝ))
    (hsmall : (z.size + 1) * ((p + 1) * (Fintype.card F * (Fintype.card F * p) + 1)) ^ 2 <
      2 ^ z.size) :
    (∃ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp)) ∧
      ∀ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp) → CmpValid z v := by
  refine threshold_excludes z
    (fun h a => (⟨(queries h a).length, Nat.lt_succ_of_le (hp h a)⟩ : Fin (p + 1)))
    (fun h a => realFeature F p (queries h a))
    (fun _ idx => sign * (gateWeight F p S idx : ℝ)) θ (fun h a => ?_) ?_
  · rw [hthr]
    have hdot : ∑ idx, sign * (gateWeight F p S idx : ℝ) * realFeature F p (queries h a) idx =
        sign * (score F (queries h a) S : ℝ) := by
      rw [← score_eq_dot F (queries h a) S (hp h a)]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [realFeature]
      ring
    rw [hdot]
  · simpa [Fintype.card_prod, Fintype.card_fin] using hsmall

private theorem cast_lt_iff (a b : ℕ) : a < 4 * b ↔ (a : ℝ) / 4 < 1 * (b : ℝ) := by
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

private theorem cast_gt_iff (a b : ℕ) : 4 * b < a ↔ -((a : ℝ) / 4) < -1 * (b : ℝ) := by
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

section Reductions

variable (z : Batch) (p r : ℕ) (S : Finset (List Bool))
  (queries : ℕ → (z.ι → Bool) → List (List Bool))
  (hp : ∀ h a, (queries h a).length ≤ p)
  (hq : ∀ h a, ∀ y ∈ queries h a, y.length ≤ r) (hS : ∀ y ∈ S, y.length ≤ r)
  (hF : 4 * (p * S.card * r) < Fintype.card F)
  (hsmall : (z.size + 1) * ((p + 1) * (Fintype.card F * (Fintype.card F * p) + 1)) ^ 2 <
    2 ^ z.size)

include hq hS hF hsmall

/-- **Disjunctive reduction to a sparse set.**  If every parity question `Q_{h,a}` of the batch
has a positive answer exactly when one of its at most `p` queries belongs to `S`, then some word
lies outside the union of feasible labellings, and every such word differs from the true answer
vector of the batch. -/
theorem sparse_disjunctive_excludes
    (hred : ∀ h a, (parityQ z h a).Sat ↔ ∃ y ∈ queries h a, y ∈ S) :
    (∃ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp)) ∧
      ∀ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp) → CmpValid z v := by
  refine sparse_gate_excludes F z p S queries hp 1 (fun _ => (Fintype.card F : ℝ) / 4)
    (fun h a => ?_) hsmall
  have hF' : 4 * ((queries h a).length * S.card * r) < Fintype.card F :=
    lt_of_le_of_lt (by gcongr; exact hp h a) hF
  exact (hred h a).trans ((disjunction_iff F _ S r (hq h a) hS hF').trans (cast_lt_iff _ _))

/-- **Disjunctive reduction of the complement** (hardness for coNP): the parity question has a
positive answer exactly when no query belongs to `S`.  The gate is complemented by negating
scores and threshold. -/
theorem sparse_co_disjunctive_excludes
    (hred : ∀ h a, (parityQ z h a).Sat ↔ ¬ ∃ y ∈ queries h a, y ∈ S) :
    (∃ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp)) ∧
      ∀ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp) → CmpValid z v := by
  refine sparse_gate_excludes F z p S queries hp (-1) (fun _ => -((Fintype.card F : ℝ) / 4))
    (fun h a => ?_) hsmall
  have hF' : 4 * ((queries h a).length * S.card * r) < Fintype.card F :=
    lt_of_le_of_lt (by gcongr; exact hp h a) hF
  exact (hred h a).trans ((not_disjunction_iff F _ S r (hq h a) hS hF').trans (cast_gt_iff _ _))

/-- **Majority reduction to a sparse set.**  If every parity question `Q_{h,a}` has a positive
answer exactly when strictly more than half of its queries (counted with repetitions) belong to
`S`, the same conclusion holds. -/
theorem sparse_majority_excludes
    (hred : ∀ h a, (parityQ z h a).Sat ↔
      (queries h a).length < 2 * (queries h a).countP (· ∈ S)) :
    (∃ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp)) ∧
      ∀ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp) → CmpValid z v := by
  refine sparse_gate_excludes F z p S queries hp 1
    (fun k => ((Fintype.card F + 2 * (k : ℕ) * Fintype.card F : ℕ) : ℝ) / 4)
    (fun h a => ?_) hsmall
  have hF' : 4 * ((queries h a).length * S.card * r) < Fintype.card F :=
    lt_of_le_of_lt (by gcongr; exact hp h a) hF
  exact (hred h a).trans ((majority_iff F _ S r (hq h a) hS hF').trans (cast_lt_iff _ _))

/-- **Majority reduction of the complement** (hardness for coNP). -/
theorem sparse_co_majority_excludes
    (hred : ∀ h a, (parityQ z h a).Sat ↔
      ¬ (queries h a).length < 2 * (queries h a).countP (· ∈ S)) :
    (∃ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp)) ∧
      ∀ v, v ∉ feasibleUnion z (sparsePoints F z p queries hp) → CmpValid z v := by
  refine sparse_gate_excludes F z p S queries hp (-1)
    (fun k => -(((Fintype.card F + 2 * (k : ℕ) * Fintype.card F : ℕ) : ℝ) / 4))
    (fun h a => ?_) hsmall
  have hF' : 4 * ((queries h a).length * S.card * r) < Fintype.card F :=
    lt_of_le_of_lt (by gcongr; exact hp h a) hF
  exact (hred h a).trans ((not_majority_iff F _ S r (hq h a) hS hF').trans (cast_gt_iff _ _))

end Reductions

end SatEnumeration
