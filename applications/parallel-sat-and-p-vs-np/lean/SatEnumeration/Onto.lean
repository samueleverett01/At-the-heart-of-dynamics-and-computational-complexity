import Mathlib

/-!
# Lemma 3.1: a binary linear map that is onto on a given set of `4^s` strings

Proof by averaging the collision count `coll P A = #{(x, x') ∈ P × P | A x = A x'}` over all
matrices `A`, followed by a variance argument showing that a missing value forces many collisions.
-/

open Matrix Finset

namespace SatEnumeration

lemma zmod2_eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

lemma two_mul_card_dot_zero {j : ℕ} (d : Fin j → ZMod 2) (hd : d ≠ 0) :
    2 * (univ.filter (fun r : Fin j → ZMod 2 => r ⬝ᵥ d = 0)).card
      = Fintype.card (Fin j → ZMod 2) := by
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra h; push Not at h; exact hd (funext h)
  have hk1 : d k = 1 := zmod2_eq_one_of_ne_zero _ hk
  set e : Fin j → ZMod 2 := Pi.single k 1
  have hshift : ∀ r : Fin j → ZMod 2, (r + e) ⬝ᵥ d = r ⬝ᵥ d + 1 := by
    intro r; rw [add_dotProduct, single_dotProduct, hk1, one_mul]
  have hinv : ∀ r : Fin j → ZMod 2, r + e + e = r := by
    intro r; funext i
    simp only [Pi.add_apply, add_assoc]
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [this, add_zero]
  have h01 : ∀ a : ZMod 2, a + 1 = 0 ↔ a ≠ 0 := by decide
  have hc : (univ.filter (fun r : Fin j → ZMod 2 => r ⬝ᵥ d = 0)).card
      = (univ.filter (fun r : Fin j → ZMod 2 => ¬ r ⬝ᵥ d = 0)).card := by
    apply Finset.card_nbij' (fun r => r + e) (fun r => r + e)
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      rw [hshift, hr]; decide
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      rw [hshift, h01]; exact hr
    · intro r _; exact hinv r
    · intro r _; exact hinv r
  rw [two_mul]
  conv_lhs => arg 2; rw [hc]
  rw [card_filter_add_card_filter_not]; rfl

lemma pow_mul_card_mulVec_zero {s j : ℕ} (d : Fin j → ZMod 2) (hd : d ≠ 0) :
    2 ^ s * (univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ d = 0)).card
      = Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) := by
  have hfilter : (univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ d = 0)).card
      = (Fintype.piFinset
          (fun _ : Fin s => univ.filter (fun r : Fin j → ZMod 2 => r ⬝ᵥ d = 0))).card := by
    refine Finset.card_equiv (Matrix.of.symm : Matrix (Fin s) (Fin j) (ZMod 2) ≃ _) ?_
    intro A
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  rw [hfilter, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow,
    two_mul_card_dot_zero d hd]
  show _ = Fintype.card (Fin s → Fin j → ZMod 2)
  simp only [Fintype.card_fun, Fintype.card_fin]

/-- Number of ordered pairs in `P × P` with equal image under `A`. -/
def coll {s j : ℕ} (P : Finset (Fin j → ZMod 2)) (A : Matrix (Fin s) (Fin j) (ZMod 2)) : ℕ :=
  ∑ x ∈ P, ∑ x' ∈ P, if A *ᵥ x = A *ᵥ x' then 1 else 0

lemma pair_count {s j : ℕ} (x x' : Fin j → ZMod 2) :
    2 ^ s * (univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ x = A *ᵥ x')).card
      + (if x = x' then Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) else 0)
      = Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2))
        + (if x = x' then 2 ^ s * Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) else 0) := by
  by_cases h : x = x'
  · subst h
    have : (univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ x = A *ᵥ x)) = univ :=
      Finset.filter_true_of_mem (fun _ _ => rfl)
    rw [this, card_univ, ite_eq_left rfl, ite_eq_left rfl]
    ring
  · simp only [h, ite_false, add_zero]
    have : (univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ x = A *ᵥ x'))
        = univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ (x - x') = 0) := by
      ext A; simp [mulVec_sub, sub_eq_zero]
    rw [this]
    exact pow_mul_card_mulVec_zero (x - x') (sub_ne_zero.2 h)

lemma sum_coll {s j : ℕ} (P : Finset (Fin j → ZMod 2)) :
    2 ^ s * (∑ A : Matrix (Fin s) (Fin j) (ZMod 2), coll P A)
      + P.card * Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2))
      = Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) * (P.card ^ 2 + 2 ^ s * P.card) := by
  set N := Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2))
  have h1 : (∑ A : Matrix (Fin s) (Fin j) (ZMod 2), coll P A)
      = ∑ x ∈ P, ∑ x' ∈ P,
          (univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ x = A *ᵥ x')).card := by
    unfold coll
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
  have h2 : P.card * N = ∑ x ∈ P, ∑ x' ∈ P, (if x = x' then N else 0) := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [Finset.sum_ite_eq, ite_eq_left hx]), sum_const,
      smul_eq_mul]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h3 : ∀ x ∈ P,
      2 ^ s * (∑ x' ∈ P,
          (univ.filter (fun A : Matrix (Fin s) (Fin j) (ZMod 2) => A *ᵥ x = A *ᵥ x')).card)
        + (∑ x' ∈ P, if x = x' then N else 0)
      = ∑ x' ∈ P, (N + if x = x' then 2 ^ s * N else 0) := by
    intro x _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x' _ => pair_count (s := s) x x')
  rw [Finset.sum_congr rfl h3]
  have h4 : ∀ x ∈ P, (∑ x' ∈ P, (N + if x = x' then 2 ^ s * N else 0))
      = P.card * N + 2 ^ s * N := by
    intro x hx
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx, sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl h4, sum_const, smul_eq_mul]
  ring

lemma exists_coll_lt {s j : ℕ} (P : Finset (Fin j → ZMod 2)) (hP : 0 < P.card) :
    ∃ A : Matrix (Fin s) (Fin j) (ZMod 2), 2 ^ s * coll P A < P.card ^ 2 + 2 ^ s * P.card := by
  by_contra hcon
  push Not at hcon
  have hN : 0 < Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) := Fintype.card_pos
  have hle : Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) * (P.card ^ 2 + 2 ^ s * P.card)
      ≤ 2 ^ s * (∑ A : Matrix (Fin s) (Fin j) (ZMod 2), coll P A) := by
    rw [Finset.mul_sum]
    calc _ = ∑ _A : Matrix (Fin s) (Fin j) (ZMod 2), (P.card ^ 2 + 2 ^ s * P.card) := by
            rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun A _ => hcon A)
  have := sum_coll (s := s) P
  have hpos : 0 < P.card * Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) := Nat.mul_pos hP hN
  omega

lemma coll_eq_sum_sq {s j : ℕ} (P : Finset (Fin j → ZMod 2)) (A : Matrix (Fin s) (Fin j) (ZMod 2)) :
    coll P A = ∑ y : Fin s → ZMod 2, (P.filter (fun x => A *ᵥ x = y)).card ^ 2 := by
  unfold coll
  have : ∀ x ∈ P, (∑ x' ∈ P, if A *ᵥ x = A *ᵥ x' then 1 else 0)
      = (P.filter (fun x' => A *ᵥ x' = A *ᵥ x)).card := by
    intro x _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext x'; simp [eq_comm]
  rw [Finset.sum_congr rfl this,
    ← Finset.sum_fiberwise' P (fun x => A *ᵥ x) (fun y => (P.filter (fun x' => A *ᵥ x' = y)).card)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [sum_const, smul_eq_mul, sq]

lemma onto_of_coll_lt {s j : ℕ} (P : Finset (Fin j → ZMod 2)) (hP : P.card = 4 ^ s)
    (A : Matrix (Fin s) (Fin j) (ZMod 2)) (hA : 2 ^ s * coll P A < P.card ^ 2 + 2 ^ s * P.card) :
    ∀ y : Fin s → ZMod 2, ∃ x ∈ P, A *ᵥ x = y := by
  intro y0
  by_contra hcon
  push Not at hcon
  set b : (Fin s → ZMod 2) → ℕ := fun y => (P.filter (fun x => A *ᵥ x = y)).card with hb
  have hb0 : b y0 = 0 := by
    simp only [hb, card_eq_zero, filter_eq_empty_iff]
    exact hcon
  have hsumb : ∑ y : Fin s → ZMod 2, b y = P.card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ (A *ᵥ x))).symm
  have hcoll : coll P A = ∑ y, b y ^ 2 := coll_eq_sum_sq P A
  set K : ℕ := 2 ^ s with hK
  have hM : P.card = K ^ 2 := by
    rw [hP, hK, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hcardY : Fintype.card (Fin s → ZMod 2) = K := by
    simp [ZMod.card, hK]
  -- the variance identity in ℤ
  have hvar : (∑ y : Fin s → ZMod 2, ((b y : ℤ) - K) ^ 2)
      = (coll P A : ℤ) - 2 * K * P.card + K * K ^ 2 := by
    have e : ∀ y : Fin s → ZMod 2, ((b y : ℤ) - K) ^ 2 = (b y : ℤ) ^ 2 - 2 * K * b y + K ^ 2 := by
      intro y; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const,
      card_univ, hcardY, nsmul_eq_mul]
    rw [hcoll, ← hsumb]
    push_cast
    ring
  have hge : ((b y0 : ℤ) - K) ^ 2 ≤ ∑ y : Fin s → ZMod 2, ((b y : ℤ) - K) ^ 2 :=
    Finset.single_le_sum (f := fun y => ((b y : ℤ) - K) ^ 2) (fun y _ => sq_nonneg _)
      (mem_univ y0)
  rw [hvar, hb0] at hge
  have hA' : (K : ℤ) * coll P A < (P.card : ℤ) ^ 2 + K * P.card := by exact_mod_cast hA
  rw [hM] at hge hA'
  push_cast at hge hA'
  have hK0 : (0 : ℤ) ≤ K := by positivity
  nlinarith

/-- **Lemma 3.1** (`lem:onto`), existence form.  Given `4^s` distinct `j`-bit strings there is a
binary linear map `A : 𝔽₂^j → 𝔽₂^s` taking every value on these strings. -/
theorem exists_matrix_onto {j s : ℕ} (P : Finset (Fin j → ZMod 2)) (hP : P.card = 4 ^ s) :
    ∃ A : Matrix (Fin s) (Fin j) (ZMod 2), ∀ y : Fin s → ZMod 2, ∃ x ∈ P, A.mulVec x = y := by
  obtain ⟨A, hA⟩ := exists_coll_lt (s := s) P (by rw [hP]; positivity)
  exact ⟨A, onto_of_coll_lt P hP A hA⟩

/-- The average of `f` over all `2^n` assignments. -/
def avg {n : ℕ} (f : (Fin n → Bool) → ℚ) : ℚ := (∑ x, f x) / 2 ^ n

/-- Restriction of `f` to assignments whose first coordinate is `b`; its `avg` is the conditional
average of `f` given that coordinate `0` is fixed to `b` (all other coordinates free). -/
def restrictFirst {n : ℕ} (f : (Fin (n + 1) → Bool) → ℚ) (b : Bool) : (Fin n → Bool) → ℚ :=
  fun t => f (Fin.cons b t)

/-- Method of conditional expectations: fix coordinate `0` to the bit with the smaller
conditional average of `f` (ties go to `false`), then fix the remaining coordinates recursively. -/
def condExpGreedy : {n : ℕ} → ((Fin n → Bool) → ℚ) → (Fin n → Bool)
  | 0, _ => fun i => i.elim0
  | _ + 1, f =>
    let b : Bool := if avg (restrictFirst f false) ≤ avg (restrictFirst f true) then false else true
    Fin.cons b (condExpGreedy (restrictFirst f b))

lemma avg_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℚ) :
    avg f = (avg (restrictFirst f false) + avg (restrictFirst f true)) / 2 := by
  unfold avg restrictFirst
  have h : (∑ x : Fin (n + 1) → Bool, f x) = ∑ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
    (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ (fun p => rfl)).symm
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  field_simp
  ring

/-- The greedy assignment is no worse than the average. -/
theorem condExpGreedy_le_avg {n : ℕ} (f : (Fin n → Bool) → ℚ) :
    f (condExpGreedy f) ≤ avg f := by
  induction n with
  | zero =>
    unfold avg
    rw [Fintype.sum_unique, pow_zero, div_one]
    exact le_of_eq (congrArg f (Subsingleton.elim _ _))
  | succ n ih =>
    rw [avg_succ]
    by_cases h : avg (restrictFirst f false) ≤ avg (restrictFirst f true)
    · have e : condExpGreedy f = Fin.cons false (condExpGreedy (restrictFirst f false)) := by
        simp only [condExpGreedy, h, ite_true]
      rw [e]
      have h2 : f (Fin.cons false (condExpGreedy (restrictFirst f false)))
          ≤ avg (restrictFirst f false) := ih _
      linarith
    · have e : condExpGreedy f = Fin.cons true (condExpGreedy (restrictFirst f true)) := by
        simp only [condExpGreedy, h, ite_false]
      rw [e]
      have h2 : f (Fin.cons true (condExpGreedy (restrictFirst f true)))
          ≤ avg (restrictFirst f true) := ih _
      push Not at h
      linarith

/-- A fixed enumeration of the matrix entries: entry `(i, k)` is bit number
`finProdFinEquiv (i, k)` (row-major order), with `false ↦ 0`, `true ↦ 1`. -/
def entryEquiv {s j : ℕ} : (Fin (s * j) → Bool) ≃ Matrix (Fin s) (Fin j) (ZMod 2) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (finTwoEquiv.symm : Bool ≃ ZMod 2)).trans
    (Equiv.curry _ _ _)).trans Matrix.of

/-- The deterministic matrix of Lemma 3.1: fix the entries one at a time (in the order given by
`entryEquiv`) by the method of conditional expectations applied to the collision count. -/
def ontoGreedy {s j : ℕ} (P : Finset (Fin j → ZMod 2)) : Matrix (Fin s) (Fin j) (ZMod 2) :=
  entryEquiv (condExpGreedy (fun v => (coll P (entryEquiv v) : ℚ)))

theorem ontoGreedy_coll_lt {s j : ℕ} (P : Finset (Fin j → ZMod 2)) (hP : 0 < P.card) :
    2 ^ s * coll P (ontoGreedy (s := s) P) < P.card ^ 2 + 2 ^ s * P.card := by
  set N := Fintype.card (Matrix (Fin s) (Fin j) (ZMod 2)) with hNdef
  have hN : 0 < N := Fintype.card_pos
  set S := ∑ A : Matrix (Fin s) (Fin j) (ZMod 2), coll P A with hS
  have hle := condExpGreedy_le_avg (fun v : Fin (s * j) → Bool => (coll P (entryEquiv v) : ℚ))
  have hsum : (∑ v : Fin (s * j) → Bool, (coll P (entryEquiv v) : ℚ)) = (S : ℚ) := by
    rw [hS, Nat.cast_sum]
    exact Fintype.sum_equiv entryEquiv _ _ (fun v => rfl)
  have hcard : (2 : ℚ) ^ (s * j) = N := by
    rw [hNdef, ← Fintype.card_congr (entryEquiv (s := s) (j := j))]
    simp
  unfold avg at hle
  rw [hsum, hcard] at hle
  change (coll P (ontoGreedy (s := s) P) : ℚ) ≤ S / N at hle
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hNq] at hle
  have key : (2 ^ s * S + P.card * N : ℚ) = N * (P.card ^ 2 + 2 ^ s * P.card) := by
    exact_mod_cast sum_coll (s := s) P
  have hMN : (0 : ℚ) < P.card * N := by
    have : (0 : ℚ) < P.card := by exact_mod_cast hP
    positivity
  have h2 : (0 : ℚ) ≤ 2 ^ s := by positivity
  have h3 : (N : ℚ) * (2 ^ s * coll P (ontoGreedy (s := s) P)) < N * (P.card ^ 2 + 2 ^ s * P.card) := by
    nlinarith [mul_le_mul_of_nonneg_left hle h2]
  have h4 := lt_of_mul_lt_mul_left h3 hNq.le
  exact_mod_cast h4

/-- The deterministic (conditional-expectation) matrix is onto on `P`. -/
theorem ontoGreedy_onto {j s : ℕ} (P : Finset (Fin j → ZMod 2)) (hP : P.card = 4 ^ s) :
    ∀ y : Fin s → ZMod 2, ∃ x ∈ P, (ontoGreedy (s := s) P).mulVec x = y :=
  onto_of_coll_lt P hP _ (ontoGreedy_coll_lt P (by rw [hP]; positivity))

end SatEnumeration
