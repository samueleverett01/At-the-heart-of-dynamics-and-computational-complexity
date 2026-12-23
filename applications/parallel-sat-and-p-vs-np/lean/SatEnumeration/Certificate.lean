import SatEnumeration.Oracle

/-!
# Section 3.1: testing a predicate of the answer vector

For a batch `z` with true answer vector `u`, a count `h` and a predicate `G` of answer vectors,
the question `Q(h,G)` asks for an indicator `w` with exactly `h` ones, with `G(w) = 1`, together
with a witness for every question at a position where `w` is one.  Every certified indicator is
coordinatewise at most `u`; at the true count `h = |u|₁` it must equal `u`, so the answer of
`Q(h,G)` is `G(u)`.
-/

namespace SatEnumeration

open Finset

/-- The number of ones of a Boolean vector. -/
def weight {ι : Type*} [Fintype ι] (v : ι → Bool) : ℕ := (univ.filter fun i => v i = true).card

theorem weight_le_card {ι : Type*} [Fintype ι] (v : ι → Bool) : weight v ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- A vector below `u` coordinatewise with the same number of ones equals `u`. -/
theorem eq_of_le_of_weight_eq {ι : Type*} [Fintype ι] {v u : ι → Bool}
    (hle : ∀ i, v i = true → u i = true) (hw : weight v = weight u) : v = u := by
  classical
  have hsub : (univ.filter fun i => v i = true) ⊆ univ.filter fun i => u i = true := by
    intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hle i hi.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by unfold weight at hw; omega)
  funext i
  have hi := congrArg (fun s => i ∈ s) heq
  simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at hi
  rw [Bool.eq_iff_iff]
  exact hi

/-- The question `Q(h,G)` of (3.1).  A witness consists of an indicator `w` and, separately for
every position of the batch, an optional witness for the question at that position. -/
def certQ (z : Batch) (h : ℕ) (G : (z.ι → Bool) → Bool) : Question where
  W := (z.ι → Bool) × ((i : z.ι) → Option (z.q i).W)
  pred := fun x =>
    decide (weight x.1 = h) && G x.1 &&
      decide (∀ i, x.1 i = true → ∃ a, x.2 i = some a ∧ (z.q i).pred a = true)

/-- `Q(h,G)` holds iff some indicator with `h` ones satisfies `G` and marks only positions whose
question has a positive answer. -/
theorem certQ_sat (z : Batch) (h : ℕ) (G : (z.ι → Bool) → Bool) :
    (certQ z h G).Sat ↔
      ∃ v : z.ι → Bool, weight v = h ∧ G v = true ∧ ∀ i, v i = true → z.truth i = true := by
  classical
  have hsat : (certQ z h G).Sat ↔
      ∃ x : (z.ι → Bool) × ((i : z.ι) → Option (z.q i).W),
        (decide (weight x.1 = h) && G x.1 &&
          decide (∀ i, x.1 i = true → ∃ a, x.2 i = some a ∧ (z.q i).pred a = true)) = true :=
    Iff.rfl
  rw [hsat]
  constructor
  · rintro ⟨⟨v, asg⟩, hx⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨hw, hG⟩, hasg⟩ := hx
    refine ⟨v, hw, hG, fun i hi => ?_⟩
    obtain ⟨a, -, ha⟩ := hasg i hi
    unfold Batch.truth
    rw [Question.ans_eq_true]
    exact ⟨a, ha⟩
  · rintro ⟨v, hw, hG, hv⟩
    have hex : ∀ i, v i = true → ∃ a, (z.q i).pred a = true := by
      intro i hi
      have := hv i hi
      unfold Batch.truth at this
      rwa [Question.ans_eq_true] at this
    refine ⟨⟨v, fun i => if hi : v i = true then some (Classical.choose (hex i hi)) else none⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hw, hG⟩, fun i hi => ?_⟩
    exact ⟨Classical.choose (hex i hi), by simp [hi], Classical.choose_spec (hex i hi)⟩

/-- **The count test.**  At the true count `h = |u|₁` the answer of `Q(h,G)` is `G(u)`. -/
theorem certQ_ans_at_true_count (z : Batch) (G : (z.ι → Bool) → Bool) :
    (certQ z (weight z.truth) G).ans = G z.truth := by
  rw [Bool.eq_iff_iff, Question.ans_eq_true, certQ_sat]
  constructor
  · rintro ⟨v, hw, hG, hv⟩
    rwa [← eq_of_le_of_weight_eq hv hw]
  · intro hG
    exact ⟨z.truth, rfl, hG, fun _ h => h⟩

end SatEnumeration
