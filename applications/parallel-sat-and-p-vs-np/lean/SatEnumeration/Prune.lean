import SatEnumeration.Certificate
import SatEnumeration.Onto

/-!
# Lemma 3.2: from one excluded vector to a short list

Fix a batch `z` with true answer vector `u` and a membership comparator for `s` questions.  For
every count `h` the candidates for `u` are built one position at a time.  While at least `4^s`
prefixes remain, a group of `4^s` of them is mapped onto `𝔽₂^s` by a matrix `A` (Lemma 3.1), the
comparator is asked about the `s` parity questions `Q(h, G_i)`, and every prefix of the group whose
image is the comparator's reply is deleted.  At least one prefix is deleted, and at the true count
the true prefix is never deleted.

The comparator is an oracle: its replies are only assumed to differ from the true answer vector
of the `s` questions asked.
-/

namespace SatEnumeration

open Finset

variable (z : Batch) (s : ℕ)

/-! ## Prefixes and parities -/

/-- The position of an index in a fixed enumeration of the batch. -/
noncomputable def pos (i : z.ι) : ℕ := (Fintype.equivFin z.ι i : ℕ)

theorem pos_lt (i : z.ι) : pos z i < Fintype.card z.ι := (Fintype.equivFin z.ι i).2

theorem pos_injective : Function.Injective (pos z) := fun _ _ h =>
  (Fintype.equivFin z.ι).injective (Fin.ext h)

/-- The prefix of `v` of length `j`, padded with zeros. -/
noncomputable def pre (j : ℕ) (v : z.ι → Bool) : z.ι → Bool :=
  fun i => v i && decide (pos z i < j)

theorem pre_zero (v : z.ι → Bool) : pre z 0 v = fun _ => false := by
  funext i
  simp [pre]

theorem pre_card (v : z.ι → Bool) : pre z (Fintype.card z.ι) v = v := by
  funext i
  simp [pre, pos_lt]

/-- A Boolean vector as a vector over `𝔽₂`. -/
noncomputable def toZ (v : z.ι → Bool) : Fin (Fintype.card z.ι) → ZMod 2 :=
  fun l => if v ((Fintype.equivFin z.ι).symm l) = true then 1 else 0

theorem toZ_injective : Function.Injective (toZ z) := by
  intro v v' h
  funext i
  have := congrFun h (Fintype.equivFin z.ι i)
  simp only [toZ, Equiv.symm_apply_apply] at this
  cases hv : v i <;> cases hv' : v' i <;> simp_all

/-- The `s` parities of `v` selected by the rows of `A`. -/
noncomputable def parities (A : Matrix (Fin s) (Fin (Fintype.card z.ι)) (ZMod 2))
    (v : z.ι → Bool) : Fin s → Bool :=
  fun i => decide (A.mulVec (toZ z v) i = 1)

/-- A subset of `P` with exactly `n` elements. -/
noncomputable def group {α : Type*} (n : ℕ) (P : Finset α) (hP : n ≤ P.card) : Finset α :=
  Classical.choose (Finset.exists_subset_card_eq hP)

theorem group_subset {α : Type*} (n : ℕ) (P : Finset α) (hP : n ≤ P.card) : group n P hP ⊆ P :=
  (Classical.choose_spec (Finset.exists_subset_card_eq hP)).1

theorem group_card {α : Type*} (n : ℕ) (P : Finset α) (hP : n ≤ P.card) :
    (group n P hP).card = n :=
  (Classical.choose_spec (Finset.exists_subset_card_eq hP)).2

/-- The matrix of Lemma 3.1 for a group of `4^s` prefixes, constructed by the method of
conditional expectations. -/
noncomputable def pruneMatrix (P : Finset (z.ι → Bool)) (hP : 4 ^ s ≤ P.card) :
    Matrix (Fin s) (Fin (Fintype.card z.ι)) (ZMod 2) :=
  ontoGreedy (s := s) ((group (4 ^ s) P hP).image (toZ z))

/-- Every word of `s` bits is the image of some prefix of the group. -/
theorem pruneMatrix_onto (P : Finset (z.ι → Bool)) (hP : 4 ^ s ≤ P.card) (y : Fin s → Bool) :
    ∃ v ∈ group (4 ^ s) P hP, parities z s (pruneMatrix z s P hP) v = y := by
  have hcard : ((group (4 ^ s) P hP).image (toZ z)).card = 4 ^ s := by
    rw [card_image_of_injective _ (toZ_injective z), group_card]
  obtain ⟨x, hx, hxy⟩ := ontoGreedy_onto ((group (4 ^ s) P hP).image (toZ z)) hcard
    (fun i => if y i = true then 1 else 0)
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
  refine ⟨v, hv, ?_⟩
  funext i
  have hi := congrFun hxy i
  unfold parities pruneMatrix
  rw [hi]
  cases y i
  · simp
  · simp

/-- The prefixes of the group whose image is the reply `y`: these are deleted. -/
noncomputable def deleted (P : Finset (z.ι → Bool)) (hP : 4 ^ s ≤ P.card) (y : Fin s → Bool) :
    Finset (z.ι → Bool) :=
  (group (4 ^ s) P hP).filter fun v => parities z s (pruneMatrix z s P hP) v = y

theorem mem_deleted (P : Finset (z.ι → Bool)) (hP : 4 ^ s ≤ P.card) (y : Fin s → Bool)
    (v : z.ι → Bool) :
    v ∈ deleted z s P hP y ↔
      v ∈ group (4 ^ s) P hP ∧ parities z s (pruneMatrix z s P hP) v = y := by
  unfold deleted
  exact mem_filter

theorem deleted_subset (P : Finset (z.ι → Bool)) (hP : 4 ^ s ≤ P.card) (y : Fin s → Bool) :
    deleted z s P hP y ⊆ P :=
  (filter_subset _ _).trans (group_subset _ P hP)

theorem deleted_nonempty (P : Finset (z.ι → Bool)) (hP : 4 ^ s ≤ P.card) (y : Fin s → Bool) :
    (deleted z s P hP y).Nonempty := by
  obtain ⟨v, hv, hvy⟩ := pruneMatrix_onto z s P hP y
  exact ⟨v, mem_filter.2 ⟨hv, hvy⟩⟩

/-- The `s` questions `Q(h, G_i)`, where `G_i(w)` is the parity of the first `j` bits of `w`
selected by row `i` of `A`. -/
noncomputable def parityBatch (h j : ℕ) (A : Matrix (Fin s) (Fin (Fintype.card z.ι)) (ZMod 2)) :
    Batch where
  ι := Fin s
  q := fun i => certQ z h fun v => parities z s A (pre z j v) i

theorem parityBatch_size (h j : ℕ) (A : Matrix (Fin s) (Fin (Fintype.card z.ι)) (ZMod 2)) :
    (parityBatch z s h j A).size = s := by
  show Fintype.card (Fin s) = s
  simp

/-- At the true count the answer vector of the `s` questions is the image of the true prefix. -/
theorem parityBatch_truth (j : ℕ) (A : Matrix (Fin s) (Fin (Fintype.card z.ι)) (ZMod 2)) :
    (parityBatch z s (weight z.truth) j A).truth = parities z s A (pre z j z.truth) := by
  funext i
  exact certQ_ans_at_true_count z fun v => parities z s A (pre z j v) i

/-! ## Pruning at one length -/

/-- Delete prefixes until fewer than `4^s` remain (at most `fuel` comparisons). -/
noncomputable def pruneLoop (h j : ℕ) :
    ℕ → Finset (z.ι → Bool) → Comp Batch CmpReply (Finset (z.ι → Bool))
  | 0, P => .done P
  | fuel + 1, P =>
    if hP : 4 ^ s ≤ P.card then
      .ask (parityBatch z s h j (pruneMatrix z s P hP)) fun y =>
        pruneLoop h j fuel (P \ deleted z s P hP y)
    else .done P

theorem pruneLoop_spec (h j fuel : ℕ) (P : Finset (z.ι → Bool)) (hfuel : P.card < 4 ^ s + fuel) :
    Comp.Sound (CmpValidAt s) (fun tr P' =>
      P'.card < 4 ^ s ∧ tr.length ≤ fuel ∧ (∀ entry ∈ tr, entry.1.size = s) ∧
      (h = weight z.truth → pre z j z.truth ∈ P → pre z j z.truth ∈ P'))
      (pruneLoop z s h j fuel P) := by
  induction fuel generalizing P with
  | zero =>
    rw [pruneLoop, Comp.sound_done]
    exact ⟨by omega, le_rfl, by simp, fun _ hp => hp⟩
  | succ fuel ih =>
    rw [pruneLoop]
    split_ifs with hP
    · rw [Comp.sound_ask]
      intro y hy
      replace hy : CmpValid _ y := hy (parityBatch_size z s h j _)
      have hdel_sub := deleted_subset z s P hP y
      have hdel_ne := deleted_nonempty z s P hP y
      have hcard : (P \ deleted z s P hP y).card < 4 ^ s + fuel := by
        rw [Finset.card_sdiff_of_subset hdel_sub]
        have := hdel_ne.card_pos
        have := Finset.card_le_card hdel_sub
        omega
      refine (ih _ hcard).mono ?_
      rintro tr P' ⟨hP', hlen, hshape, hkeep⟩
      refine ⟨hP', by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro entry hentry
        rcases List.mem_cons.1 hentry with rfl | hentry
        · exact parityBatch_size z s h j _
        · exact hshape entry hentry
      · intro hh hp
        apply hkeep hh
        rw [Finset.mem_sdiff]
        refine ⟨hp, fun hdel => hy ?_⟩
        subst hh
        rw [parityBatch_truth]
        exact ((mem_deleted z s P hP y _).1 hdel).2.symm
    · rw [Comp.sound_done]
      exact ⟨by omega, by simp, by simp, fun _ hp => hp⟩

/-! ## Extending by one position -/

/-- Extend every prefix of length `j` by both bits. -/
noncomputable def extend (j : ℕ) (P : Finset (z.ι → Bool)) : Finset (z.ι → Bool) :=
  P ∪ P.image fun v i => v i || decide (pos z i = j)

theorem extend_card_le (j : ℕ) (P : Finset (z.ι → Bool)) : (extend z j P).card ≤ 2 * P.card := by
  unfold extend
  have h1 := Finset.card_union_le P (P.image fun v i => v i || decide (pos z i = j))
  have h2 : (P.image fun v i => v i || decide (pos z i = j)).card ≤ P.card := Finset.card_image_le
  omega

theorem pre_succ_mem_extend (j : ℕ) (P : Finset (z.ι → Bool)) (u : z.ι → Bool)
    (hP : pre z j u ∈ P) : pre z (j + 1) u ∈ extend z j P := by
  unfold extend
  by_cases hbit : ∃ i, pos z i = j ∧ u i = true
  · obtain ⟨i₀, hi₀, hu₀⟩ := hbit
    refine mem_union_right _ (mem_image.2 ⟨pre z j u, hP, ?_⟩)
    funext i
    by_cases h1 : pos z i = j
    · have : i = i₀ := pos_injective z (h1.trans hi₀.symm)
      subst this
      simp [pre, h1, hu₀]
    · have h2 : (pos z i < j + 1) ↔ (pos z i < j) := by omega
      simp [pre, h1, h2]
  · refine mem_union_left _ ?_
    have : pre z (j + 1) u = pre z j u := by
      funext i
      by_cases h1 : pos z i = j
      · have hu : u i = false := by
          by_contra hne
          exact hbit ⟨i, h1, by simpa using hne⟩
        simp [pre, hu]
      · have h2 : (pos z i < j + 1) ↔ (pos z i < j) := by omega
        simp [pre, h2]
    rwa [this]

/-! ## All lengths, for one count -/

/-- The surviving prefixes of length `j` for the count `h`. -/
noncomputable def pruneAt (h : ℕ) : ℕ → Comp Batch CmpReply (Finset (z.ι → Bool))
  | 0 => pruneLoop z s h 0 (4 ^ s) {fun _ => false}
  | j + 1 => (pruneAt h j).bind fun P => pruneLoop z s h (j + 1) (4 ^ s) (extend z j P)

theorem pruneAt_spec (h j : ℕ) :
    Comp.Sound (CmpValidAt s) (fun tr P =>
      P.card < 4 ^ s ∧ tr.length ≤ (j + 1) * 4 ^ s ∧ (∀ entry ∈ tr, entry.1.size = s) ∧
      (h = weight z.truth → pre z j z.truth ∈ P)) (pruneAt z s h j) := by
  have h4 : 0 < 4 ^ s := by positivity
  induction j with
  | zero =>
    rw [pruneAt]
    refine (pruneLoop_spec z s h 0 (4 ^ s) {fun _ => false} (by simp; omega)).mono ?_
    rintro tr P ⟨hP, hlen, hshape, hkeep⟩
    refine ⟨hP, by omega, hshape, fun hh => hkeep hh ?_⟩
    rw [pre_zero]
    exact mem_singleton_self _
  | succ j ih =>
    rw [pruneAt]
    refine Comp.Sound.bind ih ?_
    rintro tr₁ P ⟨hP, hlen₁, hshape₁, hkeep₁⟩
    have hfuel : (extend z j P).card < 4 ^ s + 4 ^ s := by
      have := extend_card_le z j P
      omega
    refine (pruneLoop_spec z s h (j + 1) (4 ^ s) (extend z j P) hfuel).mono ?_
    rintro tr₂ P' ⟨hP', hlen₂, hshape₂, hkeep₂⟩
    refine ⟨hP', ?_, ?_, ?_⟩
    · rw [List.length_append]
      calc tr₁.length + tr₂.length ≤ (j + 1) * 4 ^ s + 4 ^ s := by omega
        _ = (j + 1 + 1) * 4 ^ s := by ring
    · intro entry hentry
      rcases List.mem_append.1 hentry with hentry | hentry
      · exact hshape₁ entry hentry
      · exact hshape₂ entry hentry
    · intro hh
      exact hkeep₂ hh (pre_succ_mem_extend z j P _ (hkeep₁ hh))

/-! ## All counts -/

/-- The union of the surviving vectors for the counts `0, …, H-1`. -/
noncomputable def collect : ℕ → Comp Batch CmpReply (Finset (z.ι → Bool))
  | 0 => .done ∅
  | h + 1 => (collect h).bind fun acc =>
      (pruneAt z s h (Fintype.card z.ι)).bind fun P => .done (acc ∪ P)

theorem collect_spec (H : ℕ) :
    Comp.Sound (CmpValidAt s) (fun tr acc =>
      acc.card + H ≤ H * 4 ^ s ∧ tr.length ≤ H * ((Fintype.card z.ι + 1) * 4 ^ s) ∧
      (∀ entry ∈ tr, entry.1.size = s) ∧ (weight z.truth < H → z.truth ∈ acc))
      (collect z s H) := by
  induction H with
  | zero =>
    rw [collect, Comp.sound_done]
    simp
  | succ H ih =>
    rw [collect]
    refine Comp.Sound.bind ih ?_
    rintro tr₁ acc ⟨hacc, hlen₁, hshape₁, hkeep₁⟩
    refine Comp.Sound.bind (pruneAt_spec z s H (Fintype.card z.ι)) ?_
    rintro tr₂ P ⟨hP, hlen₂, hshape₂, hkeep₂⟩
    rw [Comp.sound_done]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := Finset.card_union_le acc P
      calc (acc ∪ P).card + (H + 1) ≤ (acc.card + H) + (P.card + 1) := by omega
        _ ≤ H * 4 ^ s + 4 ^ s := by omega
        _ = (H + 1) * 4 ^ s := by ring
    · simp only [List.append_nil, List.length_append]
      calc tr₁.length + tr₂.length
          ≤ H * ((Fintype.card z.ι + 1) * 4 ^ s) + (Fintype.card z.ι + 1) * 4 ^ s := by omega
        _ = (H + 1) * ((Fintype.card z.ι + 1) * 4 ^ s) := by ring
    · intro entry hentry
      simp only [List.append_nil] at hentry
      rcases List.mem_append.1 hentry with hentry | hentry
      · exact hshape₁ entry hentry
      · exact hshape₂ entry hentry
    · intro hw
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hlt | heq
      · exact mem_union_left _ (hkeep₁ hlt)
      · refine mem_union_right _ ?_
        have := hkeep₂ heq.symm
        rwa [pre_card] at this

/-- **The list of Lemma 3.2**: run the pruning for every count `h = 0, …, k` and take the union
of the surviving vectors. -/
noncomputable def enumByComparator : Comp Batch CmpReply (EnumReply z) :=
  (collect z s (Fintype.card z.ι + 1)).bind fun acc => .done acc.toList

/-- **Lemma 3.2** (`lem:prune`).  Given a comparator for `s` questions — an oracle whose reply to
`s` questions is only assumed to differ from their true answer vector, with nothing assumed about
its replies on batches of other sizes — the procedure lists fewer
than `(k+1) 4^s` vectors including the true answer vector `u` of the batch `z` of `k` questions.
It makes at most `(k+1)² 4^s` comparisons, each on exactly `s` questions. -/
theorem enumByComparator_sound :
    Comp.Sound (CmpValidAt s) (fun tr L =>
      EnumValid z L ∧ L.length < (z.size + 1) * 4 ^ s ∧
      tr.length ≤ (z.size + 1) * ((z.size + 1) * 4 ^ s) ∧
      ∀ entry ∈ tr, entry.1.size = s) (enumByComparator z s) := by
  unfold enumByComparator
  refine Comp.Sound.bind (collect_spec z s (Fintype.card z.ι + 1)) ?_
  rintro tr acc ⟨hacc, hlen, hshape, hkeep⟩
  rw [Comp.sound_done]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hw : weight z.truth < Fintype.card z.ι + 1 :=
      Nat.lt_succ_of_le (weight_le_card _)
    exact Finset.mem_toList.2 (hkeep hw)
  · rw [Finset.length_toList]
    show acc.card < (Fintype.card z.ι + 1) * 4 ^ s
    omega
  · simpa [Batch.size] using hlen
  · simpa using hshape

end SatEnumeration
