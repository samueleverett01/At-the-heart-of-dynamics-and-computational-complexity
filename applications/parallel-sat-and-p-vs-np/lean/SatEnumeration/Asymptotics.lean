import SatEnumeration.ComparatorToSearch

/-!
# The bounds for all sufficiently large `n`

The searches fall back on exhaustive search only if some list has at least `e^{B/2}` entries,
`B = 2^{L(n)} ≥ n + 2`.  For lists of polynomial length (Theorem 1.1) and for lists built from a
comparator for `c L(n)^d` questions (Theorem 1.2) this does not happen once `n` is large.  The
number of comparisons is then `2^{O(L(n)^d)}`.
-/

namespace SatEnumeration

theorem two_pow_le_exp (N : ℕ) : (2 : ℝ) ^ N ≤ Real.exp N := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ N ≤ (Real.exp 1) ^ N := pow_le_pow_left₀ (by norm_num) he N
    _ = Real.exp N := by rw [← Real.exp_natCast_mul, mul_one]

theorem four_pow_eq (s : ℕ) : 4 ^ s = 2 ^ (2 * s) := by
  rw [pow_mul]
  norm_num

/-- `L(n)` is unbounded. -/
theorem le_L_of_two_pow_le {ℓ₀ n : ℕ} (hn : 2 ^ ℓ₀ ≤ n) : ℓ₀ ≤ L n := by
  by_contra h
  have h1 := add_two_le_two_pow_L n
  have h2 := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (not_le.1 h)
  omega

/-- `2^{c L(n)^d} ≤ e^{B/2}` for all sufficiently large `n`. -/
theorem eventually_two_pow_le_exp (c d : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ((2 ^ (c * L n ^ d) : ℕ) : ℝ) ≤ Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (c : ℝ) + 1) by positivity))
  obtain ⟨ℓ₀, hℓ₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 ^ ℓ₀, fun n hn => ?_⟩
  have hℓ : ℓ₀ ≤ L n := le_L_of_two_pow_le hn
  have hpos := L_pos n
  have hlt : ((L n : ℕ) : ℝ) ^ d / 2 ^ L n < 1 / (2 * (c : ℝ) + 1) := hℓ₀ (L n) hℓ
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hlt
  have hnat : L n ^ d * (2 * c + 1) < 2 ^ L n := by exact_mod_cast hlt
  have hsplit : 2 ^ L n = 2 * 2 ^ (L n - 1) := by
    have := Nat.two_pow_pred_mul_two hpos
    omega
  have hexp : L n ^ d * (2 * c + 1) = 2 * (c * L n ^ d) + L n ^ d := by ring
  have hhalf : c * L n ^ d ≤ 2 ^ (L n - 1) := by omega
  calc ((2 ^ (c * L n ^ d) : ℕ) : ℝ) = (2 : ℝ) ^ (c * L n ^ d) := by norm_num
    _ ≤ (2 : ℝ) ^ (2 ^ (L n - 1)) := pow_le_pow_right₀ (by norm_num) hhalf
    _ ≤ Real.exp ((2 ^ (L n - 1) : ℕ) : ℝ) := two_pow_le_exp _
    _ = Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) := by
        congr 1
        rw [hsplit]
        push_cast
        ring

/-- The largest batch of the search has fewer than `2^{7 L(n)}` questions. -/
theorem batch_size_bound {n m : ℕ} (hmn : m ≤ n) :
    (2 ^ L n) ^ 6 * (m + 1) + 1 ≤ 2 ^ (7 * L n) := by
  have hB := add_two_le_two_pow_L n
  have h1 : 1 ≤ (2 ^ L n) ^ 6 := Nat.one_le_pow _ _ (by positivity)
  calc (2 ^ L n) ^ 6 * (m + 1) + 1 ≤ (2 ^ L n) ^ 6 * (m + 1) + (2 ^ L n) ^ 6 := by omega
    _ = (2 ^ L n) ^ 6 * (m + 2) := by ring
    _ ≤ (2 ^ L n) ^ 6 * 2 ^ L n := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (7 * L n) := by ring

/-- The number of comparisons of the search of Theorem 1.2 is at most `2^{15 L(n) + 2s}`. -/
theorem comparisons_bound {n m : ℕ} (hmn : m ≤ n) (s : ℕ) :
    n * (((2 ^ L n) ^ 6 * (m + 1) + 1) * (((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ s)) ≤
      2 ^ (15 * L n + 2 * s) := by
  have hK := batch_size_bound hmn
  have hn : n ≤ 2 ^ L n := by
    have := add_two_le_two_pow_L n
    omega
  have h4 : 4 ^ s = 2 ^ (2 * s) := four_pow_eq s
  calc n * (((2 ^ L n) ^ 6 * (m + 1) + 1) * (((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ s))
      ≤ 2 ^ L n * (2 ^ (7 * L n) * (2 ^ (7 * L n) * 4 ^ s)) := by gcongr
    _ = 2 ^ (15 * L n + 2 * s) := by
        rw [h4]
        ring

/-- **Theorem 1.2, quantitative form.**  Fix integers `c` and `d`.  For all sufficiently large
`n` and every circuit with `m ≤ n` input bits, the search with a comparator for `s = c L(n)^d`
questions — an oracle only assumed to return, on `s` questions, a vector different from their true
answer vector — returns a satisfying input or reports correctly that none exists, never uses the
exhaustive fallback, compares only batches of `s` questions and makes at most
`2^{15 L(n) + 2 c L(n)^d}` comparisons. -/
theorem searchByComparator_quasipolynomial (c d : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≤ n, ∀ C : ℕ → Bool,
      Comp.Sound (CmpValidAt (c * L n ^ d)) (fun tr out =>
        (∀ y, out.answer = some y → y < 2 ^ m ∧ C y = true) ∧
        (out.answer = none → ∀ x < 2 ^ m, C x = false) ∧
        out.fallback = false ∧
        (∀ entry ∈ tr, entry.1.size = c * L n ^ d) ∧
        tr.length ≤ 2 ^ (15 * L n + 2 * (c * L n ^ d)))
        (searchByComparator (c * L n ^ d) n m C) := by
  obtain ⟨n₀, hn₀⟩ := eventually_two_pow_le_exp (7 + 2 * c) (d + 1)
  refine ⟨n₀, fun n hn m hmn C => ?_⟩
  refine (searchByComparator_sound (c * L n ^ d) hmn C).mono ?_
  rintro tr out ⟨hsome, hnone, hshape, hlen, hfb⟩
  refine ⟨hsome, hnone, hfb ?_, hshape, hlen.trans (comparisons_bound hmn _)⟩
  have hK := batch_size_bound hmn
  have hℓ := L_pos n
  have h4 : 4 ^ (c * L n ^ d) = 2 ^ (2 * (c * L n ^ d)) := four_pow_eq _
  have hexp : 7 * L n + 2 * (c * L n ^ d) ≤ (7 + 2 * c) * L n ^ (d + 1) := by
    have h1 : L n ≤ L n ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) (L n)
    have h2 : L n ^ d ≤ L n ^ (d + 1) := Nat.pow_le_pow_right hℓ (Nat.le_succ d)
    have h3 := Nat.mul_le_mul_left c h2
    have e : (7 + 2 * c) * L n ^ (d + 1) = 7 * L n ^ (d + 1) + 2 * (c * L n ^ (d + 1)) := by ring
    omega
  have hnat : ((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ (c * L n ^ d) ≤
      2 ^ ((7 + 2 * c) * L n ^ (d + 1)) := by
    calc ((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ (c * L n ^ d)
        ≤ 2 ^ (7 * L n) * 2 ^ (2 * (c * L n ^ d)) := by
          rw [h4]
          exact Nat.mul_le_mul_right _ hK
      _ = 2 ^ (7 * L n + 2 * (c * L n ^ d)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ ((7 + 2 * c) * L n ^ (d + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
  calc ((((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ (c * L n ^ d) : ℕ) : ℝ)
      ≤ ((2 ^ ((7 + 2 * c) * L n ^ (d + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) := hn₀ n hn

/-- **Theorem 1.1 with polynomially bounded lists.**  Fix an exponent `a`.  For all sufficiently
large `n`, every circuit with `m ≤ n` input bits and every enumerator whose list on a batch of `N`
questions contains the true answer vector and has at most `(N + 1)^a` entries, the search returns
a satisfying input or reports correctly that none exists, calls the enumerator at most `n` times
and never uses the exhaustive fallback. -/
theorem search_polynomial_lists (a : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≤ n, ∀ (C : ℕ → Bool) (enum : (z : Batch) → EnumReply z),
      (∀ z, EnumValid z (enum z)) → (∀ z, (enum z).length ≤ (z.size + 1) ^ a) →
      (∀ y, ((search n m C).run enum).answer = some y → y < 2 ^ m ∧ C y = true) ∧
      (((search n m C).run enum).answer = none → ∀ x < 2 ^ m, C x = false) ∧
      ((search n m C).run enum).fallback = false ∧
      ((search n m C).transcript enum).length ≤ n := by
  obtain ⟨n₀, hn₀⟩ := eventually_two_pow_le_exp (7 * a + 1) 1
  refine ⟨n₀, fun n hn m hmn C enum hvalid hpoly => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := search_correct enum hvalid hmn C
  refine ⟨h1, h2, search_no_fallback enum hmn C fun z hz => ?_, h3⟩
  have hK := batch_size_bound hmn
  have hℓ := L_pos n
  have hnat : (enum z).length < 2 ^ ((7 * a + 1) * L n ^ 1) := by
    have e : (7 * a + 1) * L n = 7 * L n * a + L n := by ring
    calc (enum z).length ≤ (z.size + 1) ^ a := hpoly z
      _ ≤ (2 ^ (7 * L n)) ^ a := Nat.pow_le_pow_left (by omega) a
      _ = 2 ^ (7 * L n * a) := (pow_mul _ _ _).symm
      _ < 2 ^ ((7 * a + 1) * L n ^ 1) :=
          Nat.pow_lt_pow_right (by norm_num) (by rw [pow_one]; omega)
  calc ((enum z).length : ℝ) < ((2 ^ ((7 * a + 1) * L n ^ 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) := hn₀ n hn

end SatEnumeration
