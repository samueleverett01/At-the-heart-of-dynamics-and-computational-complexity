import SatEnumeration.Search

/-!
# Theorem 1.1, algorithmic content: an enumerator gives a satisfying assignment

The parameters of the paper: for a circuit of encoded length `n` (which bounds its number `m` of
input bits),

  `ℓ = L(n) = ⌈log₂(n+2)⌉`,  `B = 2^ℓ`,  `q = B³`,  `t = B²`.

`search n m C` is the search of Section 2 with these parameters over the field with `q` elements.
`search_sound` is its correctness against an arbitrary (adaptive, adversarial) list oracle, and
`search_resources` is the combinatorial part of Proposition 2.4.
-/

namespace SatEnumeration

/-- `L(n) = ⌈log₂(n+2)⌉`. -/
def L (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

theorem L_pos (n : ℕ) : 0 < L n := Nat.clog_pos (by norm_num) (by omega)

theorem add_two_le_two_pow_L (n : ℕ) : n + 2 ≤ 2 ^ L n := Nat.le_pow_clog (by norm_num) _

/-- The field with `q = B³ = 2^{3ℓ}` elements. -/
abbrev Fq (ℓ : ℕ) : Type := GaloisField 2 (3 * ℓ)

noncomputable instance (ℓ : ℕ) : DecidableEq (Fq ℓ) := Classical.decEq _

noncomputable instance (ℓ : ℕ) : Fintype (Fq ℓ) := Fintype.ofFinite _

theorem card_Fq {ℓ : ℕ} (hℓ : 0 < ℓ) : Fintype.card (Fq ℓ) = 2 ^ (3 * ℓ) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (3 * ℓ) (by omega)

/-- A fixed identification of field elements with `3ℓ`-bit blocks. -/
noncomputable def coding {ℓ : ℕ} (hℓ : 0 < ℓ) : Fq ℓ ≃ Fin (2 ^ (3 * ℓ)) :=
  Fintype.equivFinOfCardEq (card_Fq hℓ)

/-- The estimate `(t-1)(r-1) < q/2` in the proof of Lemma 2.1, for every circuit with at most `n`
input bits. -/
theorem separation_params {n m : ℕ} (hmn : m ≤ n) :
    2 * ((2 ^ (2 * L n) - 1) * (blocks (3 * L n) m - 1)) < 2 ^ (3 * L n) := by
  have hℓ := L_pos n
  have hB := add_two_le_two_pow_L n
  set B := 2 ^ L n with hBdef
  have ht : 2 ^ (2 * L n) = B * B := by rw [hBdef, ← pow_add]; congr 1; omega
  have hq : 2 ^ (3 * L n) = B * B * B := by rw [hBdef, ← pow_add, ← pow_add]; congr 1; omega
  rw [ht, hq]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have : blocks (3 * L n) m = 0 := by
      unfold blocks
      rw [hm]
      exact Nat.div_eq_of_lt (by omega)
    rw [this]
    have : 0 < B * B * B := by positivity
    simpa using this
  · set r₁ := blocks (3 * L n) m - 1 with hr₁
    have h1 : 3 * L n * r₁ < m := mul_blocks_pred_lt (by omega) hm
    have h2 : 3 * r₁ ≤ 3 * L n * r₁ := by nlinarith
    have h3 : 3 * r₁ < B := by omega
    have h4 : (B * B - 1) * r₁ ≤ B * B * r₁ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h5 : B * B * (3 * r₁) < B * B * B := by
      have hBB : 0 < B * B := by positivity
      exact Nat.mul_lt_mul_of_pos_left h3 hBB
    have h6 : B * B * (3 * r₁) = 3 * (B * B * r₁) := by ring
    omega

/-- **The search of Theorem 1.1.**  `C` is the Boolean function of a circuit with `m` input bits
and encoded length `n ≥ m`; inputs are numbers below `2^m`.  The computation queries a list oracle
for batches of NP-questions and returns a satisfying input or `none`. -/
noncomputable def search (n m : ℕ) (C : ℕ → Bool) : Comp Batch EnumReply Outcome :=
  searchLoop (coding (L_pos n)) (2 * L n) (by have := L_pos n; omega) m C id

/-- **Theorem 1.1, algorithmic content.**  Suppose every list returned by the oracle contains the
true answer vector of its batch; nothing else is assumed about the lists, which may depend on the
whole history.  Then `search` returns a satisfying input of the circuit, or reports correctly that
none exists. -/
theorem search_sound {n m : ℕ} (hmn : m ≤ n) (C : ℕ → Bool) :
    Comp.Sound EnumValid (fun _ out =>
      (∀ y, out.answer = some y → y < 2 ^ m ∧ C y = true) ∧
      (out.answer = none → ∀ x < 2 ^ m, C x = false)) (search n m C) := by
  refine (searchLoop_sound (coding (L_pos n)) (2 * L n) _ m C id (separation_params hmn)).mono ?_
  rintro tr out ⟨hsome, hnone⟩
  refine ⟨fun y hy => ?_, hnone⟩
  obtain ⟨x, hx, hC, rfl⟩ := hsome y hy
  exact ⟨hx, hC⟩

/-- With the paper's parameters the cover condition follows from `H e^{-B/2} < 1`. -/
theorem coverCond_of_exp {ℓ H : ℕ} (hH : (H : ℝ) * Real.exp (-((2 ^ ℓ : ℕ) : ℝ) / 2) < 1) :
    CoverCond (3 * ℓ) (2 * ℓ) H := by
  have := cover_condition_of_exp (B := 2 ^ ℓ) (H := H) (by positivity) hH
  unfold CoverCond
  have h1 : 3 * ℓ - 2 * ℓ = ℓ := by omega
  have h2 : (2 ^ ℓ) ^ 2 = 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
  rw [h1, ← h2]
  exact this

/-- **Proposition 2.4, combinatorial part.**  Whatever the oracle replies, the search for a
circuit with `m ≤ n` input bits

* submits at most `m / ℓ ≤ n` batches;
* each batch consists of `q² (m' + 1) = B⁶ (m' + 1)` questions for some `m' ≤ m`;
* uses the exhaustive fallback only if some list had at least `e^{B/2}` entries, in which case
  the square of its length is at least `2^n`. -/
theorem search_resources {n m : ℕ} (hmn : m ≤ n) (C : ℕ → Bool) :
    Comp.Sound (fun _ _ => True) (fun tr out =>
      tr.length ≤ m / L n ∧ tr.length ≤ n ∧
      (∀ entry ∈ tr, ∃ m' ≤ m, entry.1.size = (2 ^ L n) ^ 6 * (m' + 1)) ∧
      (out.fallback = true → ∃ entry ∈ tr,
        Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) ≤ entry.2.length ∧
        (2 : ℝ) ^ n ≤ (entry.2.length : ℝ) ^ 2)) (search n m C) := by
  have hℓ := L_pos n
  refine (searchLoop_resources (coding (L_pos n)) (2 * L n) (by omega) m C id).mono ?_
  rintro tr out ⟨hlen, hshape, hfb⟩
  have hsub : 3 * L n - 2 * L n = L n := by omega
  rw [hsub] at hlen
  refine ⟨hlen, ?_, ?_, ?_⟩
  · calc tr.length ≤ m / L n := hlen
      _ ≤ m := Nat.div_le_self _ _
      _ ≤ n := hmn
  · intro entry hentry
    obtain ⟨m', hm', D', hD'⟩ := hshape entry hentry
    refine ⟨m', hm', ?_⟩
    rw [hD', cellBatch_size]
    congr 1
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  · intro hf
    obtain ⟨entry, hentry, hcond⟩ := hfb hf
    refine ⟨entry, hentry, ?_⟩
    have hexp : Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) ≤ entry.2.length := by
      by_contra hlt
      apply hcond
      apply coverCond_of_exp
      have hpos : 0 < Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) := Real.exp_pos _
      have : (entry.2.length : ℝ) < Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) := not_le.1 hlt
      have hneg : Real.exp (-((2 ^ L n : ℕ) : ℝ) / 2) = (Real.exp (((2 ^ L n : ℕ) : ℝ) / 2))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [hneg, ← div_eq_mul_inv, div_lt_one hpos]
      exact this
    refine ⟨hexp, ?_⟩
    -- `2^n ≤ e^n ≤ e^B = (e^{B/2})² ≤ H²`
    have hB : (n : ℝ) ≤ ((2 ^ L n : ℕ) : ℝ) := by
      have := add_two_le_two_pow_L n
      exact_mod_cast (by omega : n ≤ 2 ^ L n)
    have h2 : (2 : ℝ) ^ n ≤ Real.exp n := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) he n
        _ = Real.exp n := by rw [← Real.exp_natCast_mul, mul_one]
    calc (2 : ℝ) ^ n ≤ Real.exp n := h2
      _ ≤ Real.exp ((2 ^ L n : ℕ) : ℝ) := Real.exp_le_exp.2 hB
      _ = (Real.exp (((2 ^ L n : ℕ) : ℝ) / 2)) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
      _ ≤ (entry.2.length : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp 2

/-- **Theorem 1.1 for a fixed enumerator.**  Let `enum` be any function that maps every batch to a
list containing its true answer vector.  Then the search run against `enum` returns a satisfying
input of the circuit or reports correctly that none exists; it calls `enum` at most `n` times, on
batches of `B⁶ (m' + 1)` questions with `m' ≤ m`. -/
theorem search_correct (enum : (z : Batch) → EnumReply z) (henum : ∀ z, EnumValid z (enum z))
    {n m : ℕ} (hmn : m ≤ n) (C : ℕ → Bool) :
    (∀ y, ((search n m C).run enum).answer = some y → y < 2 ^ m ∧ C y = true) ∧
    (((search n m C).run enum).answer = none → ∀ x < 2 ^ m, C x = false) ∧
    ((search n m C).transcript enum).length ≤ n ∧
    ∀ entry ∈ (search n m C).transcript enum,
      ∃ m' ≤ m, entry.1.size = (2 ^ L n) ^ 6 * (m' + 1) := by
  have h1 := (search_sound hmn C).run enum henum
  have h2 := ((search_resources hmn C).weaken (valid' := EnumValid) (fun _ _ _ => trivial)).run
    enum henum
  exact ⟨h1.1, h1.2, h2.2.1, h2.2.2.1⟩

/-- If the lists for batches of at most `B⁶ (m + 1)` questions have fewer than `e^{B/2}` entries
(for instance if the lists have polynomial length and `n` is large), the exhaustive fallback is
never used. -/
theorem search_no_fallback (enum : (z : Batch) → EnumReply z) {n m : ℕ} (hmn : m ≤ n)
    (C : ℕ → Bool)
    (hshort : ∀ z : Batch, z.size ≤ (2 ^ L n) ^ 6 * (m + 1) →
      ((enum z).length : ℝ) < Real.exp (((2 ^ L n : ℕ) : ℝ) / 2)) :
    ((search n m C).run enum).fallback = false := by
  have h2 := (search_resources hmn C).run enum (fun _ => trivial)
  by_contra hf
  obtain ⟨entry, hentry, hexp, -⟩ := h2.2.2.2 (by simpa using hf)
  have hreply : entry.2 = enum entry.1 := by
    clear hexp h2 hf
    revert hentry
    generalize search n m C = c
    induction c with
    | done r => intro h; simp [Comp.transcript] at h
    | ask q k ih =>
      intro h
      rcases List.mem_cons.1 h with rfl | h
      · rfl
      · exact ih _ h
  rw [hreply] at hexp
  obtain ⟨m', hm', hsz⟩ := h2.2.2.1 entry hentry
  have hsize : entry.1.size ≤ (2 ^ L n) ^ 6 * (m + 1) := by
    rw [hsz]
    exact Nat.mul_le_mul_left _ (by omega)
  exact absurd (hshort entry.1 hsize) (not_lt.2 hexp)

end SatEnumeration
