import SatEnumeration.ComparatorToSearch
import SatEnumeration.Threshold

/-!
# Theorem 1.3, threshold assertion: from one threshold gate to a satisfying assignment

A feature map assigns to every question a "length" in a finite set `Λ` and a real feature vector
indexed by a finite set `K`.  The hypothesis is that for every batch of `s` questions the parity
questions `Q_{h,a}` are classified by linear threshold functions, one for each length, whose
weights and thresholds are arbitrary real numbers.

From the feature map alone we define a comparator: a word outside the union of the feasible
labellings (`thresholdCmp`).  Under the hypothesis it is a valid comparator for `s` questions, so
the search of Theorem 1.2 run against it finds a satisfying assignment.

The feature map is an arbitrary function here; its computability in polynomial time, and the
polynomial-time solution of the linear systems, are not part of the formalization.
-/

namespace SatEnumeration

variable {Λ K : Type} [Fintype Λ] [DecidableEq Λ] [Fintype K]

/-- The points of the block embedding assigned to the parity questions of a batch. -/
noncomputable def parityPoints (len : Question → Λ) (feat : Question → K → ℝ) (z : Batch) :
    ℕ → (z.ι → Bool) → Λ × Option K → ℝ :=
  fun h a => blockFeature (len (parityQ z h a)) (feat (parityQ z h a))

/-- The comparator obtained from a feature map: a word outside the union of the feasible
labellings, if there is one.  The weights and thresholds do not enter the definition. -/
noncomputable def thresholdCmp (len : Question → Λ) (feat : Question → K → ℝ) (z : Batch) :
    CmpReply z := by
  classical exact
    if h : ∃ v, v ∉ feasibleUnion z (parityPoints len feat z) then Classical.choose h
    else fun _ => false

/-- If the parity questions of the batch are classified by one threshold function per length, and
`(s+1) D² < 2^s` for the dimension `D = |Λ| (|K| + 1)`, the comparator's reply differs from the
true answer vector. -/
theorem thresholdCmp_valid (len : Question → Λ) (feat : Question → K → ℝ) (w : Λ → K → ℝ)
    (θ : Λ → ℝ) (z : Batch)
    (hthr : ∀ h a, (parityQ z h a).Sat ↔
      θ (len (parityQ z h a)) < ∑ k, w (len (parityQ z h a)) k * feat (parityQ z h a) k)
    (hsmall : (z.size + 1) * (Fintype.card Λ * (Fintype.card K + 1)) ^ 2 < 2 ^ z.size) :
    CmpValid z (thresholdCmp len feat z) := by
  obtain ⟨hex, hall⟩ := threshold_excludes z (fun h a => len (parityQ z h a))
    (fun h a => feat (parityQ z h a)) w θ hthr hsmall
  have hex' : ∃ v, v ∉ feasibleUnion z (parityPoints len feat z) := hex
  unfold thresholdCmp
  split
  · rename_i h
    exact hall _ (Classical.choose_spec h)
  · rename_i h
    exact absurd hex' h

/-- **Theorem 1.3, threshold assertion (algorithmic content).**  Suppose that for every batch of
`s` questions each parity question `Q_{h,a}` has a positive answer exactly when
`⟨w_l, f(Q_{h,a})⟩ > θ_l`, where `l` is its length, for some real weights and thresholds, and that
`(s+1) D² < 2^s` with `D = |Λ| (|K| + 1)`.  Then the search of Theorem 1.2, run against the
comparator defined from the feature map alone, returns a satisfying input of the circuit or
reports correctly that none exists.  Every comparison is on `s` questions and at most
`n (K'+1)² 4^s` comparisons are made, `K' = B⁶ (m + 1)`. -/
theorem search_of_threshold_gate (len : Question → Λ) (feat : Question → K → ℝ)
    (w : Λ → K → ℝ) (θ : Λ → ℝ) (s : ℕ)
    (hthr : ∀ z : Batch, z.size = s → ∀ h a, (parityQ z h a).Sat ↔
      θ (len (parityQ z h a)) < ∑ k, w (len (parityQ z h a)) k * feat (parityQ z h a) k)
    (hsmall : (s + 1) * (Fintype.card Λ * (Fintype.card K + 1)) ^ 2 < 2 ^ s)
    {n m : ℕ} (hmn : m ≤ n) (C : ℕ → Bool) :
    (∀ y, ((searchByComparator s n m C).run (thresholdCmp len feat)).answer = some y →
      y < 2 ^ m ∧ C y = true) ∧
    (((searchByComparator s n m C).run (thresholdCmp len feat)).answer = none →
      ∀ x < 2 ^ m, C x = false) ∧
    (∀ entry ∈ (searchByComparator s n m C).transcript (thresholdCmp len feat),
      entry.1.size = s) ∧
    ((searchByComparator s n m C).transcript (thresholdCmp len feat)).length ≤
      n * (((2 ^ L n) ^ 6 * (m + 1) + 1) * (((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ s)) :=
  searchByComparator_correct s (thresholdCmp len feat)
    (fun z hz => thresholdCmp_valid len feat w θ z (hthr z hz) (by rw [hz]; exact hsmall)) hmn C

end SatEnumeration
