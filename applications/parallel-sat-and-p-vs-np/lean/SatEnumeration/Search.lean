import SatEnumeration.Oracle
import SatEnumeration.Cover
import SatEnumeration.Cells

/-!
# Section 2: from a list to a satisfying assignment

A circuit with `m` input bits is modelled by its Boolean function `D : ℕ → Bool` on inputs
`x < 2^m`.  The search keeps a current circuit `D` and a decoder `dec` that turns solutions of `D`
into solutions of the original circuit.  One round

* asks one batch (`cellBatch`): for every cell `(a,v)` whether it is occupied, and for every bit
  `i` whether some solution in the cell has bit `i` equal to one;
* tests the strings proposed by every list entry for every cell (`verify`);
* discards the tables with fewer than `q t / 2` ones (`retained`), and reports unsatisfiability if
  none is left;
* covers the retained tables greedily by at most `t` cells `T` and passes to the restricted
  circuit, whose inputs are an index into `T` and all blocks but the first (`stepCirc`, `stepDec`).

The parameters are generic: `q = 2^w` is the field size and `t = 2^τ` the cover budget, with
`τ < w`; the paper takes `w = 3ℓ` and `τ = 2ℓ`.
-/

namespace SatEnumeration

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {w : ℕ}

/-! ## Solutions and exhaustive search -/

/-- The satisfying inputs of a circuit with `m` input bits. -/
def sols (m : ℕ) (D : ℕ → Bool) : Finset ℕ := (range (2 ^ m)).filter fun x => D x = true

theorem mem_sols {m : ℕ} {D : ℕ → Bool} {x : ℕ} : x ∈ sols m D ↔ x < 2 ^ m ∧ D x = true := by
  simp [sols]

/-- Exhaustive search over all `2^m` inputs. -/
def exhaust (m : ℕ) (D : ℕ → Bool) : Option ℕ := (List.range (2 ^ m)).find? D

theorem exhaust_eq_some {m : ℕ} {D : ℕ → Bool} {x : ℕ} (h : exhaust m D = some x) :
    x < 2 ^ m ∧ D x = true :=
  ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), List.find?_some h⟩

theorem exhaust_eq_none {m : ℕ} {D : ℕ → Bool} (h : exhaust m D = none) :
    ∀ x < 2 ^ m, D x = false := by
  unfold exhaust at h
  rw [List.find?_eq_none] at h
  intro x hx
  simpa using h x (List.mem_range.2 hx)

/-! ## What to ask in one batch -/

/-- The batch of Section 2.2 for the current circuit `D` on `m` bits.  Position `((a,v), none)`
asks whether the cell `(a,v)` is occupied; position `((a,v), some i)` asks whether some solution
in that cell has bit `i` equal to one.  Every question has the inputs of `D` as its witnesses. -/
def cellBatch (e : F ≃ Fin (2 ^ w)) (m : ℕ) (D : ℕ → Bool) : Batch where
  ι := (F × F) × Option (Fin m)
  q := fun i =>
    { W := Fin (2 ^ m)
      pred := fun x => D x && decide (encEval e (blocks w m) x i.1.1 = i.1.2) &&
        (match i.2 with
          | none => true
          | some j => (x : ℕ).testBit j) }

theorem cellBatch_size (e : F ≃ Fin (2 ^ w)) (m : ℕ) (D : ℕ → Bool) :
    (cellBatch e m D).size = (2 ^ w) ^ 2 * (m + 1) := by
  have hF : Fintype.card F = 2 ^ w := by simpa using Fintype.card_congr e
  show Fintype.card ((F × F) × Option (Fin m)) = _
  simp [hF, pow_two]

theorem cellBatch_sat_none (e : F ≃ Fin (2 ^ w)) (m : ℕ) (D : ℕ → Bool) (c : F × F) :
    ((cellBatch e m D).q (c, none)).Sat ↔
      ∃ x : Fin (2 ^ m), D x = true ∧ encEval e (blocks w m) x c.1 = c.2 := by
  show (∃ x : Fin (2 ^ m),
    (D x && decide (encEval e (blocks w m) x c.1 = c.2) && true) = true) ↔ _
  simp

theorem cellBatch_sat_some (e : F ≃ Fin (2 ^ w)) (m : ℕ) (D : ℕ → Bool) (c : F × F)
    (j : Fin m) :
    ((cellBatch e m D).q (c, some j)).Sat ↔
      ∃ x : Fin (2 ^ m), (D x = true ∧ encEval e (blocks w m) x c.1 = c.2) ∧
        (x : ℕ).testBit j = true := by
  show (∃ x : Fin (2 ^ m),
    (D x && decide (encEval e (blocks w m) x c.1 = c.2) && (x : ℕ).testBit j) = true) ↔ _
  simp

theorem cellBatch_truth_none (e : F ≃ Fin (2 ^ w)) (m : ℕ) (D : ℕ → Bool) (c : F × F) :
    (cellBatch e m D).truth (c, none) = true ↔
      ∃ x ∈ sols m D, encEval e (blocks w m) x c.1 = c.2 := by
  unfold Batch.truth
  rw [Question.ans_eq_true, cellBatch_sat_none]
  constructor
  · rintro ⟨x, hD, hc⟩
    exact ⟨x, mem_sols.2 ⟨x.2, hD⟩, hc⟩
  · rintro ⟨x, hx, hc⟩
    obtain ⟨hlt, hD⟩ := mem_sols.1 hx
    exact ⟨⟨x, hlt⟩, hD, hc⟩

theorem cellBatch_truth_some (e : F ≃ Fin (2 ^ w)) (m : ℕ) (D : ℕ → Bool) (c : F × F)
    (j : Fin m) :
    (cellBatch e m D).truth (c, some j) = true ↔
      ∃ x ∈ sols m D, encEval e (blocks w m) x c.1 = c.2 ∧ x.testBit j = true := by
  unfold Batch.truth
  rw [Question.ans_eq_true, cellBatch_sat_some]
  constructor
  · rintro ⟨x, ⟨hD, hc⟩, hbit⟩
    exact ⟨x, mem_sols.2 ⟨x.2, hD⟩, hc, hbit⟩
  · rintro ⟨x, hx, hc, hbit⟩
    obtain ⟨hlt, hD⟩ := mem_sols.1 hx
    exact ⟨⟨x, hlt⟩, ⟨hD, hc⟩, hbit⟩

/-! ## Reading the list -/

/-- The input proposed by a list entry `v` for the cell `c`: its `m` bit answers for that cell,
read as a string. -/
def proposal (m : ℕ) (v : (F × F) × Option (Fin m) → Bool) (c : F × F) : ℕ :=
  Nat.ofBits fun j : Fin m => v (c, some j)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem proposal_lt (m : ℕ) (v : (F × F) × Option (Fin m) → Bool) (c : F × F) :
    proposal m v c < 2 ^ m := Nat.ofBits_lt_two_pow _

/-- All inputs proposed by the list: one for every entry and every cell. -/
noncomputable def candidates (m : ℕ) (L : List ((F × F) × Option (Fin m) → Bool)) : List ℕ :=
  L.flatMap fun v => (univ : Finset (F × F)).toList.map (proposal m v)

/-- Direct verification: test `D` on every proposed input. -/
noncomputable def verify (m : ℕ) (D : ℕ → Bool) (L : List ((F × F) × Option (Fin m) → Bool)) :
    Option ℕ :=
  (candidates m L).find? D

omit [Field F] [DecidableEq F] in
theorem verify_eq_some {m : ℕ} {D : ℕ → Bool} {L : List ((F × F) × Option (Fin m) → Bool)}
    {y : ℕ} (h : verify m D L = some y) : y < 2 ^ m ∧ D y = true := by
  refine ⟨?_, List.find?_some h⟩
  have hmem := List.mem_of_find?_eq_some h
  simp only [candidates, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨v, _, c, _, rfl⟩ := hmem
  exact proposal_lt m v c

/-- If a solution is alone in its cell, the true entry proposes exactly that solution. -/
theorem proposal_truth_of_alone (e : F ≃ Fin (2 ^ w)) {m : ℕ} {D : ℕ → Bool} {x : ℕ}
    (hx : x ∈ sols m D) (a : F)
    (halone : ∀ y ∈ sols m D,
      encEval e (blocks w m) y a = encEval e (blocks w m) x a → y = x) :
    proposal m (cellBatch e m D).truth (a, encEval e (blocks w m) x a) = x := by
  unfold proposal
  have hbits : (fun j : Fin m => (cellBatch e m D).truth ((a, encEval e (blocks w m) x a), some j))
      = fun j : Fin m => x.testBit j := by
    funext j
    rw [Bool.eq_iff_iff, cellBatch_truth_some]
    constructor
    · rintro ⟨y, hy, hc, hbit⟩
      rwa [← halone y hy hc]
    · intro hbit
      exact ⟨x, hx, rfl, hbit⟩
  rw [hbits, Nat.ofBits_testBit, Nat.mod_eq_of_lt (mem_sols.1 hx).1]

/-- If verification fails although the true entry is on the list, no solution is alone in a
cell. -/
theorem not_alone_of_verify_eq_none (e : F ≃ Fin (2 ^ w)) {m : ℕ} {D : ℕ → Bool}
    {L : EnumReply (cellBatch e m D)} (hL : EnumValid (cellBatch e m D) L)
    (hv : verify m D L = none) {x : ℕ} (hx : x ∈ sols m D) (a : F) :
    ¬ ∀ y ∈ sols m D, encEval e (blocks w m) y a = encEval e (blocks w m) x a → y = x := by
  intro halone
  have hprop := proposal_truth_of_alone e hx a halone
  unfold verify at hv
  rw [List.find?_eq_none] at hv
  have hmem : x ∈ candidates m L :=
    List.mem_flatMap.2 ⟨(cellBatch e m D).truth, hL,
      List.mem_map.2 ⟨(a, encEval e (blocks w m) x a), Finset.mem_toList.2 (Finset.mem_univ _),
        hprop⟩⟩
  exact hv x hmem (mem_sols.1 hx).2

/-- The table of occupied cells proposed by a list entry. -/
def tableOf (m : ℕ) (v : (F × F) × Option (Fin m) → Bool) : Finset (F × F) :=
  univ.filter fun c => v (c, none) = true

theorem tableOf_truth (e : F ≃ Fin (2 ^ w)) (m : ℕ) (D : ℕ → Bool) :
    tableOf m (cellBatch e m D).truth = occupiedCells e (blocks w m) (sols m D) := by
  ext c
  simp only [tableOf, occupiedCells, mem_filter, mem_univ, true_and]
  exact cellBatch_truth_none e m D c

/-- The proposed tables with at least `q t / 2` ones, where `q = 2^w` and `t = 2^τ`. -/
def retained (w τ m : ℕ) (L : List ((F × F) × Option (Fin m) → Bool)) : List (Finset (F × F)) :=
  (L.map (tableOf m)).filter fun T => decide (2 ^ w * 2 ^ τ ≤ 2 * T.card)

/-- Section 2.2: if verification fails on a satisfiable circuit, the true table of occupied cells
has at least `q t / 2` ones, so it is retained. -/
theorem occupiedCells_mem_retained (e : F ≃ Fin (2 ^ w)) (hw : 0 < w) (τ : ℕ) {m : ℕ}
    {D : ℕ → Bool} (hsep : 2 * ((2 ^ τ - 1) * (blocks w m - 1)) < 2 ^ w)
    {L : EnumReply (cellBatch e m D)} (hL : EnumValid (cellBatch e m D) L)
    (hv : verify m D L = none) (hne : (sols m D).Nonempty) :
    occupiedCells e (blocks w m) (sols m D) ∈ retained w τ m L := by
  have hF : Fintype.card F = 2 ^ w := by simpa using Fintype.card_congr e
  have hS : ∀ x ∈ sols m D, x < (2 ^ w) ^ blocks w m := fun x hx =>
    lt_of_lt_of_le (mem_sols.1 hx).1 (two_pow_le_blocks hw m)
  have hsep' : 2 * ((2 ^ τ - 1) * (blocks w m - 1)) < Fintype.card F := by rwa [hF]
  -- more than `t` solutions, since no solution is alone in a cell
  have hmany : 2 ^ τ ≤ (sols m D).card := by
    by_contra hlt
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ha⟩ := exists_isolating_cell e (blocks w m) (2 ^ τ) (sols m D) hS (by omega)
      hsep' hx
    exact not_alone_of_verify_eq_none e hL hv hx a ha
  have hdense := card_occupiedCells e (blocks w m) (2 ^ τ) (sols m D) hS hmany hsep'
  rw [hF] at hdense
  unfold retained
  rw [List.mem_filter]
  refine ⟨List.mem_map.2 ⟨(cellBatch e m D).truth, hL, tableOf_truth e m D⟩, ?_⟩
  simpa using hdense

/-! ## Replacing one coefficient by an index -/

/-- The decoder of one step, equation (2.2).  The new input `x'` consists of an index
`x' % 2^τ` into the list `T` of selected cells and the old blocks `p_1, …, p_{r-1}`, namely
`x' / 2^τ`.  For the selected pair `(a,v)` the first block is the unique `p_0` with
`P_x(a) = v`. -/
def stepDec (e : F ≃ Fin (2 ^ w)) (r' τ : ℕ) (T : List (F × F)) (x' : ℕ) : ℕ :=
  match T[x' % 2 ^ τ]? with
  | none => 0
  | some c => ofF e (c.2 - c.1 * encEval e r' (x' / 2 ^ τ) c.1) + 2 ^ w * (x' / 2 ^ τ)

/-- The circuit of the next step: check the index, reconstruct the old input, evaluate `D`. -/
def stepCirc (e : F ≃ Fin (2 ^ w)) (r' τ : ℕ) (T : List (F × F)) (D : ℕ → Bool) (x' : ℕ) : Bool :=
  decide (x' % 2 ^ τ < T.length) && D (stepDec e r' τ T x')

omit [Fintype F] [DecidableEq F] in
/-- Each accepted input of the new circuit decodes to a solution of `D` lying in a selected
cell. -/
theorem stepCirc_decodes (e : F ≃ Fin (2 ^ w)) {r' τ m : ℕ} (hm : w ≤ m) (T : List (F × F))
    (D : ℕ → Bool) {x' : ℕ} (hx' : x' < 2 ^ (m - w + τ)) (h : stepCirc e r' τ T D x' = true) :
    stepDec e r' τ T x' < 2 ^ m ∧ D (stepDec e r' τ T x') = true ∧
      ∃ c ∈ T, encEval e (r' + 1) (stepDec e r' τ T x') c.1 = c.2 := by
  unfold stepCirc at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hidx, hD⟩ := h
  have hget : T[x' % 2 ^ τ]? = some T[x' % 2 ^ τ] := List.getElem?_eq_getElem hidx
  set c := T[x' % 2 ^ τ] with hc
  have hdec : stepDec e r' τ T x' =
      ofF e (c.2 - c.1 * encEval e r' (x' / 2 ^ τ) c.1) + 2 ^ w * (x' / 2 ^ τ) := by
    unfold stepDec
    rw [hget]
  set y := x' / 2 ^ τ with hy
  set h₀ := ofF e (c.2 - c.1 * encEval e r' y c.1) with hh₀
  have hh₀lt : h₀ < 2 ^ w := ofF_lt e _
  have hylt : y < 2 ^ (m - w) := by
    rw [hy]
    apply Nat.div_lt_of_lt_mul
    rwa [mul_comm, ← pow_add]
  have hpow : 2 ^ m = 2 ^ w * 2 ^ (m - w) := by rw [← pow_add]; congr 1; omega
  have hmod : (h₀ + 2 ^ w * y) % 2 ^ w = h₀ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh₀lt]
  have hdiv : (h₀ + 2 ^ w * y) / 2 ^ w = y := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hh₀lt, zero_add]
  refine ⟨?_, hD, c, List.getElem_mem hidx, ?_⟩
  · rw [hdec, hpow]
    calc h₀ + 2 ^ w * y < 2 ^ w + 2 ^ w * y := by omega
      _ = 2 ^ w * (y + 1) := by ring
      _ ≤ 2 ^ w * 2 ^ (m - w) := Nat.mul_le_mul_left _ hylt
  · rw [hdec, encEval, hmod, hdiv, hh₀, toF_ofF]
    ring

omit [Fintype F] in
/-- Every solution of `D` in a selected cell is the decoding of an accepted input of the new
circuit. -/
theorem stepCirc_complete (e : F ≃ Fin (2 ^ w)) {r' τ m : ℕ} (hm : w ≤ m) (T : List (F × F))
    (hT : T.length ≤ 2 ^ τ) (D : ℕ → Bool) {x : ℕ} (hx : x < 2 ^ m) (hD : D x = true)
    {c : F × F} (hc : c ∈ T) (hcell : encEval e (r' + 1) x c.1 = c.2) :
    ∃ x' < 2 ^ (m - w + τ), stepCirc e r' τ T D x' = true ∧ stepDec e r' τ T x' = x := by
  set idx := T.idxOf c with hidx
  have hidxlt : idx < T.length := List.idxOf_lt_length_iff.2 hc
  have hidxτ : idx < 2 ^ τ := lt_of_lt_of_le hidxlt hT
  set y := x / 2 ^ w with hy
  have hpow : 2 ^ m = 2 ^ w * 2 ^ (m - w) := by rw [← pow_add]; congr 1; omega
  have hylt : y < 2 ^ (m - w) := by
    rw [hy]
    apply Nat.div_lt_of_lt_mul
    rwa [← hpow]
  have hmod : (idx + 2 ^ τ * y) % 2 ^ τ = idx := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hidxτ]
  have hdiv : (idx + 2 ^ τ * y) / 2 ^ τ = y := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos τ), Nat.div_eq_of_lt hidxτ, zero_add]
  have hget : T[idx]? = some c := List.getElem?_idxOf hc
  have hdec : stepDec e r' τ T (idx + 2 ^ τ * y) = x := by
    unfold stepDec
    rw [hmod, hdiv, hget]
    have hval : c.2 - c.1 * encEval e r' y c.1 = toF e (x % 2 ^ w) := by
      rw [← hcell, encEval]
      ring
    show ofF e (c.2 - c.1 * encEval e r' y c.1) + 2 ^ w * y = x
    rw [hval, ofF_toF, Nat.mod_mod, hy, add_comm]
    exact Nat.div_add_mod x (2 ^ w)
  refine ⟨idx + 2 ^ τ * y, ?_, ?_, hdec⟩
  · calc idx + 2 ^ τ * y < 2 ^ τ + 2 ^ τ * y := by omega
      _ = 2 ^ τ * (y + 1) := by ring
      _ ≤ 2 ^ τ * 2 ^ (m - w) := Nat.mul_le_mul_left _ hylt
      _ = 2 ^ (m - w + τ) := by rw [← pow_add, add_comm]
  · unfold stepCirc
    rw [hdec, hD, hmod]
    simp [hidxlt]

/-! ## One round -/

/-- The decision of one round after reading the list. -/
inductive Round (F : Type) where
  /-- Direct verification found a solution `y` of the current circuit. -/
  | found (y : ℕ)
  /-- No proposed table is dense: report unsatisfiability. -/
  | unsat
  /-- Continue with the restriction to the selected cells. -/
  | restrict (T : List (F × F))
  /-- The greedy cover failed (the list is enormous): search exhaustively. -/
  | giveUp

/-- One round of Section 2: verification, pruning of sparse tables, greedy cover. -/
noncomputable def roundStep (w τ m : ℕ) (D : ℕ → Bool)
    (L : List ((F × F) × Option (Fin m) → Bool)) : Round F :=
  match verify m D L with
  | some y => .found y
  | none =>
    if (retained w τ m L).isEmpty then .unsat
    else if ∀ tab ∈ retained w τ m L, ∃ p ∈ greedyCover (2 ^ τ) (retained w τ m L), p ∈ tab then
      .restrict (greedyCover (2 ^ τ) (retained w τ m L))
    else .giveUp

omit [Field F] in
theorem roundStep_found {τ m : ℕ} {D : ℕ → Bool} {L : List ((F × F) × Option (Fin m) → Bool)}
    {y : ℕ} (h : roundStep w τ m D L = .found y) : y < 2 ^ m ∧ D y = true := by
  unfold roundStep at h
  split at h
  · rename_i y' hv
    cases h
    exact verify_eq_some hv
  · split_ifs at h

theorem roundStep_unsat (e : F ≃ Fin (2 ^ w)) (hw : 0 < w) {τ m : ℕ} {D : ℕ → Bool}
    (hsep : 2 * ((2 ^ τ - 1) * (blocks w m - 1)) < 2 ^ w)
    {L : EnumReply (cellBatch e m D)} (hL : EnumValid (cellBatch e m D) L)
    (h : roundStep w τ m D L = .unsat) : ∀ x < 2 ^ m, D x = false := by
  unfold roundStep at h
  split at h
  · cases h
  · rename_i hv
    split_ifs at h with hempty
    intro x hx
    by_contra hD
    have hne : (sols m D).Nonempty := ⟨x, mem_sols.2 ⟨hx, by simpa using hD⟩⟩
    have hmem := occupiedCells_mem_retained e hw τ hsep hL hv hne
    rw [List.isEmpty_iff] at hempty
    rw [hempty] at hmem
    simp at hmem

theorem roundStep_restrict (e : F ≃ Fin (2 ^ w)) (hw : 0 < w) {τ m : ℕ} {D : ℕ → Bool}
    (hsep : 2 * ((2 ^ τ - 1) * (blocks w m - 1)) < 2 ^ w)
    {L : EnumReply (cellBatch e m D)} (hL : EnumValid (cellBatch e m D) L)
    {T : List (F × F)} (h : roundStep w τ m D L = .restrict T) :
    T.length ≤ 2 ^ τ ∧ ((sols m D).Nonempty →
      ∃ c ∈ T, ∃ x ∈ sols m D, encEval e (blocks w m) x c.1 = c.2) := by
  unfold roundStep at h
  split at h
  · cases h
  · rename_i hv
    split_ifs at h with hempty hcov
    cases h
    refine ⟨greedyCover_length_le _ _, fun hne => ?_⟩
    obtain ⟨p, hpT, hp⟩ := hcov _ (occupiedCells_mem_retained e hw τ hsep hL hv hne)
    refine ⟨p, hpT, ?_⟩
    simpa [occupiedCells] using hp

/-- The numerical condition under which the greedy cover of `H` dense tables succeeds:
`H (1 - 1/(2·2^(w-τ)))^(2^τ) < 1`. -/
def CoverCond (w τ H : ℕ) : Prop :=
  H * (2 * 2 ^ (w - τ) - 1) ^ (2 ^ τ) < (2 * 2 ^ (w - τ)) ^ (2 ^ τ)

theorem roundStep_giveUp (e : F ≃ Fin (2 ^ w)) {τ m : ℕ} (hτ : τ ≤ w) {D : ℕ → Bool}
    {L : List ((F × F) × Option (Fin m) → Bool)} (h : roundStep w τ m D L = .giveUp) :
    ¬ CoverCond w τ L.length := by
  intro hcond
  have hF : Fintype.card F = 2 ^ w := by simpa using Fintype.card_congr e
  have : Nonempty F := ⟨0⟩
  unfold roundStep at h
  split at h
  · cases h
  · split_ifs at h with hempty hcov
    apply hcov
    apply greedyCover_hits (c := 1) (e := 2 * 2 ^ (w - τ))
    · intro T hT
      have hT' : 2 ^ w * 2 ^ τ ≤ 2 * T.card := by
        have := (List.mem_filter.1 hT).2
        simpa using this
      have hsplit : 2 ^ w = 2 ^ (w - τ) * 2 ^ τ := by rw [← pow_add]; congr 1; omega
      rw [Fintype.card_prod, hF]
      calc 1 * (2 ^ w * 2 ^ w) = 2 ^ (w - τ) * (2 ^ w * 2 ^ τ) := by rw [hsplit]; ring
        _ ≤ 2 ^ (w - τ) * (2 * T.card) := Nat.mul_le_mul_left _ hT'
        _ = 2 * 2 ^ (w - τ) * T.card := by ring
    · have hlen : (retained w τ m L).length ≤ L.length := by
        unfold retained
        exact (List.length_filter_le _ _).trans (by simp)
      have hsub : 2 * 2 ^ (w - τ) - 1 = 2 * 2 ^ (w - τ) - 1 := rfl
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hlen) hcond

/-! ## The search -/

/-- The result of a search: the satisfying input found (if any), and whether the exhaustive
fallback after a failed cover was used. -/
structure Outcome where
  /-- A satisfying input of the original circuit, or `none` for "unsatisfiable". -/
  answer : Option ℕ
  /-- Whether the search ended in the exhaustive fallback after a failed cover. -/
  fallback : Bool

/-- The search of Section 2 on the current circuit `D` with `m` input bits; `dec` decodes inputs
of `D` to inputs of the original circuit.  Each round submits one batch. -/
noncomputable def searchLoop (e : F ≃ Fin (2 ^ w)) (τ : ℕ) (hτ : τ < w) :
    ℕ → (ℕ → Bool) → (ℕ → ℕ) → Comp Batch EnumReply Outcome
  | m, D, dec =>
    if _h : m ≤ w then .done ⟨(exhaust m D).map dec, false⟩
    else .ask (cellBatch e m D) fun L =>
      match roundStep w τ m D L with
      | .found y => .done ⟨some (dec y), false⟩
      | .unsat => .done ⟨none, false⟩
      | .restrict T =>
        searchLoop e τ hτ (m - w + τ) (stepCirc e (blocks w m - 1) τ T D)
          (dec ∘ stepDec e (blocks w m - 1) τ T)
      | .giveUp => .done ⟨(exhaust m D).map dec, true⟩
termination_by m => m
decreasing_by omega

/-- **Correctness of the search** (Lemma 2.3 and Section 2.4).  Whatever lists the oracle
returns, as long as each contains the true answer vector of its batch: an answer `some y` is the
decoding of a solution of `D`, and the answer `none` means that `D` is unsatisfiable. -/
theorem searchLoop_sound (e : F ≃ Fin (2 ^ w)) (τ : ℕ) (hτ : τ < w) (m : ℕ) (D : ℕ → Bool)
    (dec : ℕ → ℕ) (hsep : 2 * ((2 ^ τ - 1) * (blocks w m - 1)) < 2 ^ w) :
    Comp.Sound EnumValid (fun _ out =>
      (∀ y, out.answer = some y → ∃ x < 2 ^ m, D x = true ∧ dec x = y) ∧
      (out.answer = none → ∀ x < 2 ^ m, D x = false)) (searchLoop e τ hτ m D dec) := by
  have hw : 0 < w := by omega
  induction m using Nat.strong_induction_on generalizing D dec with
  | _ m ih =>
    rw [searchLoop]
    split_ifs with hm
    · -- few input bits: exhaustive search
      rw [Comp.sound_done]
      refine ⟨fun y hy => ?_, fun hnone => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
        exact ⟨x, (exhaust_eq_some hx).1, (exhaust_eq_some hx).2, rfl⟩
      · exact exhaust_eq_none (Option.map_eq_none_iff.1 hnone)
    · rw [Comp.sound_ask]
      intro L hL
      have hr : blocks w m - 1 + 1 = blocks w m := by
        have := le_mul_blocks hw m
        have : 0 < blocks w m := by
          rcases Nat.eq_zero_or_pos (blocks w m) with h0 | h0
          · rw [h0] at this; omega
          · exact h0
        omega
      split
      · -- verification succeeded
        rename_i y hy
        rw [Comp.sound_done]
        obtain ⟨hlt, hD⟩ := roundStep_found hy
        exact ⟨fun y' hy' => ⟨y, hlt, hD, by simpa using hy'⟩, fun h => by simp at h⟩
      · -- no dense table
        rename_i hu
        rw [Comp.sound_done]
        exact ⟨fun y hy => by simp at hy, fun _ => roundStep_unsat e hw hsep hL hu⟩
      · -- restriction and recursion
        rename_i T hT
        obtain ⟨hTlen, hTocc⟩ := roundStep_restrict e hw hsep hL hT
        have hm' : m - w + τ < m := by omega
        have hsep' : 2 * ((2 ^ τ - 1) * (blocks w (m - w + τ) - 1)) < 2 ^ w := by
          refine lt_of_le_of_lt ?_ hsep
          have := blocks_mono w hm'.le
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        refine (ih (m - w + τ) hm' _ _ hsep').mono ?_
        rintro tr out ⟨hsome, hnone⟩
        refine ⟨fun y hy => ?_, fun hn x hx => ?_⟩
        · obtain ⟨x', hx', hD', hdec⟩ := hsome y hy
          obtain ⟨hlt, hD, -⟩ := stepCirc_decodes e (by omega) T D hx' hD'
          exact ⟨_, hlt, hD, hdec⟩
        · by_contra hD
          have hDx : D x = true := by simpa using hD
          obtain ⟨c, hcT, x₁, hx₁, hcell⟩ := hTocc ⟨x, mem_sols.2 ⟨hx, hDx⟩⟩
          obtain ⟨hx₁lt, hDx₁⟩ := mem_sols.1 hx₁
          rw [← hr] at hcell
          obtain ⟨x', hx', hD', -⟩ :=
            stepCirc_complete e (by omega) T hTlen D hx₁lt hDx₁ hcT hcell
          rw [hnone hn x' hx'] at hD'
          exact Bool.false_ne_true hD'
      · -- failed cover: exhaustive search
        rw [Comp.sound_done]
        refine ⟨fun y hy => ?_, fun hnone => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
          exact ⟨x, (exhaust_eq_some hx).1, (exhaust_eq_some hx).2, rfl⟩
        · exact exhaust_eq_none (Option.map_eq_none_iff.1 hnone)

/-- **Resources of the search** (the combinatorial part of Proposition 2.4).  Whatever the
oracle replies:

* at most `m / (w - τ)` batches are submitted;
* each batch is the cell batch of a circuit with at most `m` input bits, so it consists of
  `q² (m' + 1)` questions about `m'`-bit witnesses;
* the exhaustive fallback is used only if some list was too long for the greedy cover. -/
theorem searchLoop_resources (e : F ≃ Fin (2 ^ w)) (τ : ℕ) (hτ : τ < w) (m : ℕ) (D : ℕ → Bool)
    (dec : ℕ → ℕ) :
    Comp.Sound (fun _ _ => True) (fun tr out =>
      tr.length ≤ m / (w - τ) ∧
      (∀ entry ∈ tr, ∃ m' ≤ m, ∃ D' : ℕ → Bool, entry.1 = cellBatch e m' D') ∧
      (out.fallback = true → ∃ entry ∈ tr, ¬ CoverCond w τ entry.2.length))
      (searchLoop e τ hτ m D dec) := by
  induction m using Nat.strong_induction_on generalizing D dec with
  | _ m ih =>
    rw [searchLoop]
    split_ifs with hm
    · rw [Comp.sound_done]
      simp
    · rw [Comp.sound_ask]
      intro L _
      have hfirst : (⟨cellBatch e m D, L⟩ : Σ z, EnumReply z).1 = cellBatch e m D := rfl
      split
      · rw [Comp.sound_done]
        refine ⟨?_, ?_, by simp⟩
        · simp only [List.length_cons, List.length_nil]
          exact (Nat.one_le_div_iff (by omega)).2 (by omega)
        · intro entry hentry
          rw [List.mem_singleton] at hentry
          exact ⟨m, le_rfl, D, by rw [hentry]⟩
      · rw [Comp.sound_done]
        refine ⟨?_, ?_, by simp⟩
        · simp only [List.length_cons, List.length_nil]
          exact (Nat.one_le_div_iff (by omega)).2 (by omega)
        · intro entry hentry
          rw [List.mem_singleton] at hentry
          exact ⟨m, le_rfl, D, by rw [hentry]⟩
      · have hm' : m - w + τ < m := by omega
        refine (ih (m - w + τ) hm' _ _).mono ?_
        rintro tr out ⟨hlen, hshape, hfb⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_cons]
          have hd : 0 < w - τ := by omega
          have h1 : (m - w + τ) / (w - τ) + 1 = (m - w + τ + (w - τ)) / (w - τ) :=
            (Nat.add_div_right _ hd).symm
          have h2 : m - w + τ + (w - τ) = m := by omega
          rw [h2] at h1
          omega
        · intro entry hentry
          rcases List.mem_cons.1 hentry with rfl | hentry
          · exact ⟨m, le_rfl, D, rfl⟩
          · obtain ⟨m'', hm'', D', hD'⟩ := hshape entry hentry
            exact ⟨m'', by omega, D', hD'⟩
        · intro hf
          obtain ⟨entry, hentry, hcond⟩ := hfb hf
          exact ⟨entry, List.mem_cons_of_mem _ hentry, hcond⟩
      · rename_i hg
        rw [Comp.sound_done]
        refine ⟨?_, ?_, fun _ => ⟨_, List.mem_singleton_self _, roundStep_giveUp e hτ.le hg⟩⟩
        · simp only [List.length_cons, List.length_nil]
          exact (Nat.one_le_div_iff (by omega)).2 (by omega)
        · intro entry hentry
          rw [List.mem_singleton] at hentry
          exact ⟨m, le_rfl, D, by rw [hentry]⟩

end SatEnumeration
