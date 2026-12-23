import Mathlib

/-!
# Section 5.4: majority and disjunctive reductions to a sparse set as one threshold gate

Words are `List Bool`.  A word `z` is encoded by the polynomial `wordPoly z` whose coefficient
string in descending order is `1z`.  For a list of queries and a finite set `S` (the members of
the sparse set up to the relevant length) the score `W` counts coincidences of polynomial values
over all arguments and all query–member pairs.
-/

open Polynomial

namespace SatEnumeration

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The polynomial with coefficient string `1z` in descending order. -/
noncomputable def wordPoly (z : List Bool) : F[X] :=
  z.foldl (fun p b => X * p + C (if b then 1 else 0)) 1

set_option linter.unusedSectionVars false

theorem wordPoly_concat (z : List Bool) (b : Bool) :
    wordPoly F (z ++ [b]) = X * wordPoly F z + C (if b then 1 else 0) := by
  simp [wordPoly, List.foldl_append]

theorem wordPoly_nil : wordPoly F [] = 1 := by simp [wordPoly]

theorem wordPoly_monic_natDegree (z : List Bool) :
    (wordPoly F z).Monic ∧ (wordPoly F z).natDegree = z.length := by
  induction z using List.reverseRecOn with
  | nil => simp [wordPoly_nil]
  | append_singleton z b ih =>
    obtain ⟨hm, hd⟩ := ih
    have hX : (X * wordPoly F z).Monic := monic_X.mul hm
    have hXd : (X * wordPoly F z).natDegree = z.length + 1 := by
      rw [natDegree_X_mul hm.ne_zero, hd]
    rw [wordPoly_concat]
    refine ⟨hX.add_of_left ?_, ?_⟩
    · refine lt_of_le_of_lt (degree_C_le) ?_
      rw [degree_eq_natDegree hX.ne_zero, hXd]
      exact_mod_cast Nat.succ_pos _
    · rw [natDegree_add_C, hXd]; simp

theorem wordPoly_natDegree (z : List Bool) : (wordPoly F z).natDegree = z.length :=
  (wordPoly_monic_natDegree F z).2

theorem wordPoly_injective : Function.Injective (wordPoly F) := by
  intro z
  induction z using List.reverseRecOn with
  | nil =>
    intro y h
    have := wordPoly_natDegree F y
    rw [← h, wordPoly_nil, natDegree_one] at this
    exact (List.eq_nil_of_length_eq_zero this.symm).symm
  | append_singleton z b ih =>
    intro y h
    rcases List.eq_nil_or_concat y with hy | ⟨y', b', rfl⟩
    · subst hy
      have := wordPoly_natDegree F (z ++ [b])
      rw [h, wordPoly_nil, natDegree_one] at this
      simp at this
    · rw [List.concat_eq_append] at h ⊢
      rw [wordPoly_concat, wordPoly_concat] at h
      have h0 := congrArg (fun p : F[X] => p.coeff 0) h
      simp only [coeff_add, coeff_X_mul_zero, coeff_C_zero, zero_add] at h0
      have hb : b = b' := by
        cases b <;> cases b' <;> simp_all
      subst hb
      have h1 : X * wordPoly F z = X * wordPoly F y' := add_right_cancel h
      rw [ih (mul_left_cancel₀ X_ne_zero h1)]

/-- Two different words of length at most `r` agree in value at at most `r` arguments. -/
theorem card_agree_le {z y : List Bool} (hzy : z ≠ y) {r : ℕ} (hz : z.length ≤ r)
    (hy : y.length ≤ r) :
    (Finset.univ.filter fun a : F => (wordPoly F z).eval a = (wordPoly F y).eval a).card ≤ r := by
  set d := wordPoly F z - wordPoly F y
  have hd : d ≠ 0 := sub_ne_zero.mpr fun h => hzy (wordPoly_injective F h)
  calc _ ≤ d.roots.toFinset.card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp [Multiset.mem_toFinset, mem_roots hd, d, ha]
    _ ≤ Multiset.card d.roots := Multiset.toFinset_card_le _
    _ ≤ d.natDegree := card_roots' _
    _ ≤ max (wordPoly F z).natDegree (wordPoly F y).natDegree := natDegree_sub_le _ _
    _ ≤ r := by rw [wordPoly_natDegree, wordPoly_natDegree]; omega

/-- Number of queries (with repetitions) whose polynomial takes value `v` at `a`. -/
noncomputable def cellCount (queries : List (List Bool)) (a v : F) : ℕ :=
  queries.countP fun z => (wordPoly F z).eval a = v

/-- Number of members of `S` whose polynomial takes value `v` at `a`. -/
noncomputable def cellWeight (S : Finset (List Bool)) (a v : F) : ℕ :=
  (S.filter fun y => (wordPoly F y).eval a = v).card

/-- The score `W`: coincidences over all arguments and all query–member pairs. -/
noncomputable def score (queries : List (List Bool)) (S : Finset (List Bool)) : ℕ :=
  ∑ a : F, ∑ v : F, cellCount F queries a v * cellWeight F S a v

/-- Feature bits: the unary encoding (with `p` bits) of the count in each cell.  They depend only
on the queries. -/
noncomputable def feature (p : ℕ) (queries : List (List Bool)) : F × F × Fin p → ℕ :=
  fun idx => if (idx.2.2 : ℕ) < cellCount F queries idx.1 idx.2.1 then 1 else 0

/-- Weights: every bit of cell `(a,v)` gets the number of members with value `v` at `a`.  They
depend only on the sparse set. -/
noncomputable def gateWeight (p : ℕ) (S : Finset (List Bool)) : F × F × Fin p → ℕ :=
  fun idx => cellWeight F S idx.1 idx.2.1

theorem score_nil (S : Finset (List Bool)) : score F [] S = 0 := by
  simp [score, cellCount]

theorem score_cons (z : List Bool) (qs : List (List Bool)) (S : Finset (List Bool)) :
    score F (z :: qs) S = score F qs S + ∑ y ∈ S,
      (Finset.univ.filter fun a : F => (wordPoly F z).eval a = (wordPoly F y).eval a).card := by
  have h1 : ∀ a v, cellCount F (z :: qs) a v =
      cellCount F qs a v + if (wordPoly F z).eval a = v then 1 else 0 := by
    intro a v; simp [cellCount, List.countP_cons]
  simp only [score, h1, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  simp only [cellWeight, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [eq_comm]

theorem word_bounds (z : List Bool) (S : Finset (List Bool)) (r : ℕ) (hz : z.length ≤ r)
    (hS : ∀ y ∈ S, y.length ≤ r) :
    Fintype.card F * (if z ∈ S then 1 else 0) ≤ ∑ y ∈ S,
      (Finset.univ.filter fun a : F => (wordPoly F z).eval a = (wordPoly F y).eval a).card ∧
    ∑ y ∈ S, (Finset.univ.filter fun a : F => (wordPoly F z).eval a = (wordPoly F y).eval a).card
      ≤ Fintype.card F * (if z ∈ S then 1 else 0) + S.card * r := by
  have hle : ∀ T : Finset (List Bool), T ⊆ S → z ∉ T → ∑ y ∈ T,
      (Finset.univ.filter fun a : F => (wordPoly F z).eval a = (wordPoly F y).eval a).card
        ≤ T.card * r := by
    intro T hT hzT
    rw [← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
    exact card_agree_le F (by rintro rfl; exact hzT hy) hz (hS y (hT hy))
  by_cases hzS : z ∈ S
  · simp only [hzS, ↓reduceIte]; rw [← Finset.add_sum_erase S _ hzS]
    have hzz : (Finset.univ.filter fun a : F =>
        (wordPoly F z).eval a = (wordPoly F z).eval a).card = Fintype.card F := by simp
    rw [hzz]
    have h2 := hle (S.erase z) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    have h3 : (S.erase z).card * r ≤ S.card * r :=
      Nat.mul_le_mul_right _ (Finset.card_erase_le)
    constructor <;> omega
  · simp only [hzS, ↓reduceIte]
    exact ⟨by simp, by simpa using hle S le_rfl hzS⟩

theorem score_bounds_aux (queries : List (List Bool)) (S : Finset (List Bool)) (r : ℕ)
    (hq : ∀ z ∈ queries, z.length ≤ r) (hS : ∀ y ∈ S, y.length ≤ r) :
    Fintype.card F * queries.countP (· ∈ S) ≤ score F queries S ∧
      score F queries S ≤ Fintype.card F * queries.countP (· ∈ S) +
        queries.length * S.card * r := by
  induction queries with
  | nil => simp [score_nil]
  | cons z qs ih =>
    obtain ⟨ih1, ih2⟩ := ih fun w hw => hq w (List.mem_cons_of_mem _ hw)
    obtain ⟨h1, h2⟩ := word_bounds F z S r (hq z List.mem_cons_self) hS
    rw [score_cons, List.countP_cons, List.length_cons]
    have e : (if decide (z ∈ S) = true then 1 else 0) = (if z ∈ S then 1 else 0) := by
      by_cases h : z ∈ S <;> simp [h]
    rw [e, mul_add, add_mul, add_mul, one_mul]
    constructor <;> omega

theorem sum_fin_lt (p c : ℕ) (hc : c ≤ p) :
    ∑ i : Fin p, (if (i : ℕ) < c then 1 else 0) = c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < c then 1 else 0), Finset.sum_boole]
  have : (Finset.range p).filter (· < c) = Finset.range c := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp [this]

/-- The score is a linear form in the feature bits. -/
theorem score_eq_dot {p : ℕ} (queries : List (List Bool)) (S : Finset (List Bool))
    (hp : queries.length ≤ p) :
    ∑ idx, gateWeight F p S idx * feature F p queries idx = score F queries S := by
  simp only [Fintype.sum_prod_type, gateWeight, feature, mul_ite, mul_one, mul_zero]
  unfold score
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
  have hc : cellCount F queries a v ≤ p := List.countP_le_length.trans hp
  calc _ = ∑ i : Fin p, (if (i : ℕ) < cellCount F queries a v then 1 else 0) *
        cellWeight F S a v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
    _ = _ := by rw [← Finset.sum_mul, sum_fin_lt p _ hc]

/-- `c ≤ W/q < c + 1/4`, where `c` is the number of positive replies (with repetitions). -/
theorem score_bounds (queries : List (List Bool)) (S : Finset (List Bool)) (r : ℕ)
    (hq : ∀ z ∈ queries, z.length ≤ r) (hS : ∀ y ∈ S, y.length ≤ r)
    (hF : 4 * (queries.length * S.card * r) < Fintype.card F) :
    Fintype.card F * queries.countP (· ∈ S) ≤ score F queries S ∧
      4 * score F queries S < 4 * (Fintype.card F * queries.countP (· ∈ S)) + Fintype.card F := by
  obtain ⟨h1, h2⟩ := score_bounds_aux F queries S r hq hS
  exact ⟨h1, by omega⟩

/-- Disjunction is the threshold test `W/q > 1/4`. -/
theorem disjunction_iff (queries : List (List Bool)) (S : Finset (List Bool)) (r : ℕ)
    (hq : ∀ z ∈ queries, z.length ≤ r) (hS : ∀ y ∈ S, y.length ≤ r)
    (hF : 4 * (queries.length * S.card * r) < Fintype.card F) :
    (∃ z ∈ queries, z ∈ S) ↔ Fintype.card F < 4 * score F queries S := by
  obtain ⟨h1, h2⟩ := score_bounds F queries S r hq hS hF
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  have hc : (∃ z ∈ queries, z ∈ S) ↔ 0 < queries.countP (· ∈ S) := by simp
  rw [hc]
  generalize queries.countP (· ∈ S) = c at *
  generalize Fintype.card F = q at *
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp at h2 ⊢; omega
  · have : q ≤ q * c := Nat.le_mul_of_pos_right _ hc
    constructor <;> intro <;> omega

/-- The complementary gate is also a strict threshold test. -/
theorem not_disjunction_iff (queries : List (List Bool)) (S : Finset (List Bool)) (r : ℕ)
    (hq : ∀ z ∈ queries, z.length ≤ r) (hS : ∀ y ∈ S, y.length ≤ r)
    (hF : 4 * (queries.length * S.card * r) < Fintype.card F) :
    (¬ ∃ z ∈ queries, z ∈ S) ↔ 4 * score F queries S < Fintype.card F := by
  obtain ⟨h1, h2⟩ := score_bounds F queries S r hq hS hF
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  have hc : (∃ z ∈ queries, z ∈ S) ↔ 0 < queries.countP (· ∈ S) := by simp
  rw [hc]
  generalize queries.countP (· ∈ S) = c at *
  generalize Fintype.card F = q at *
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp at h2 ⊢; omega
  · have : q ≤ q * c := Nat.le_mul_of_pos_right _ hc
    constructor <;> intro <;> omega

/-- Strict majority is the threshold test `W/q - k/2 > 1/4`. -/
theorem majority_iff (queries : List (List Bool)) (S : Finset (List Bool)) (r : ℕ)
    (hq : ∀ z ∈ queries, z.length ≤ r) (hS : ∀ y ∈ S, y.length ≤ r)
    (hF : 4 * (queries.length * S.card * r) < Fintype.card F) :
    queries.length < 2 * queries.countP (· ∈ S) ↔
      Fintype.card F + 2 * queries.length * Fintype.card F < 4 * score F queries S := by
  obtain ⟨h1, h2⟩ := score_bounds F queries S r hq hS hF
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  generalize queries.countP (· ∈ S) = c at *
  generalize Fintype.card F = q at *
  generalize queries.length = k at *
  have e1 : q * (2 * c) = 2 * (q * c) := by ring
  have e2 : 2 * k * q = 2 * (q * k) := by ring
  constructor
  · intro h
    have : q * (k + 1) ≤ q * (2 * c) := Nat.mul_le_mul_left _ h
    rw [mul_add, mul_one] at this
    omega
  · intro h
    by_contra hk
    have : q * (2 * c) ≤ q * k := Nat.mul_le_mul_left _ (by omega)
    omega

/-- The complementary gate is also a strict threshold test. -/
theorem not_majority_iff (queries : List (List Bool)) (S : Finset (List Bool)) (r : ℕ)
    (hq : ∀ z ∈ queries, z.length ≤ r) (hS : ∀ y ∈ S, y.length ≤ r)
    (hF : 4 * (queries.length * S.card * r) < Fintype.card F) :
    ¬ queries.length < 2 * queries.countP (· ∈ S) ↔
      4 * score F queries S < Fintype.card F + 2 * queries.length * Fintype.card F := by
  obtain ⟨h1, h2⟩ := score_bounds F queries S r hq hS hF
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  generalize queries.countP (· ∈ S) = c at *
  generalize Fintype.card F = q at *
  generalize queries.length = k at *
  have e1 : q * (2 * c) = 2 * (q * c) := by ring
  have e2 : 2 * k * q = 2 * (q * k) := by ring
  constructor
  · intro hk
    have : q * (2 * c) ≤ q * k := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro h hk
    have : q * (k + 1) ≤ q * (2 * c) := Nat.mul_le_mul_left _ hk
    rw [mul_add, mul_one] at this
    omega


end SatEnumeration
