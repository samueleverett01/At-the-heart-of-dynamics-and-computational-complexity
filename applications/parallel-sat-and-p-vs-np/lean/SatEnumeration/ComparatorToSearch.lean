import SatEnumeration.EnumToSearch
import SatEnumeration.Prune

/-!
# Theorem 1.2, algorithmic content: a membership comparator gives a satisfying assignment

Compose Lemma 3.2 with the search of Section 2: every batch submitted by the search is answered
by the list that the pruning procedure builds from a comparator for `s` questions.
-/

namespace SatEnumeration

/-- The search of Theorem 1.2: the search of Section 2 in which every list is produced by prefix
pruning with a membership comparator for `s` questions. -/
noncomputable def searchByComparator (s n m : ℕ) (C : ℕ → Bool) : Comp Batch CmpReply Outcome :=
  (search n m C).simulate fun z => enumByComparator z s

/-- **Theorem 1.2, algorithmic content.**  Let the comparator be an oracle whose reply to `s`
questions is only assumed to differ from their true answer vector (nothing is assumed about its
replies on batches of other sizes, and none is asked).  For a circuit with `m ≤ n`
input bits, with `K = B⁶ (m + 1)` the maximal batch size of the search:

* the search returns a satisfying input or reports correctly that none exists;
* every comparison is on exactly `s` questions;
* at most `n (K+1)² 4^s` comparisons are made;
* if `(K+1) 4^s ≤ e^{B/2}`, the exhaustive fallback is never used. -/
theorem searchByComparator_sound (s : ℕ) {n m : ℕ} (hmn : m ≤ n) (C : ℕ → Bool) :
    Comp.Sound (CmpValidAt s) (fun tr out =>
      (∀ y, out.answer = some y → y < 2 ^ m ∧ C y = true) ∧
      (out.answer = none → ∀ x < 2 ^ m, C x = false) ∧
      (∀ entry ∈ tr, entry.1.size = s) ∧
      tr.length ≤ n * (((2 ^ L n) ^ 6 * (m + 1) + 1) * (((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ s)) ∧
      ((((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ s : ℕ) ≤ Real.exp (((2 ^ L n : ℕ) : ℝ) / 2) →
        out.fallback = false))
      (searchByComparator s n m C) := by
  set K := (2 ^ L n) ^ 6 * (m + 1) with hK
  -- the lists produced by pruning are valid and short
  let valid₂ : (z : Batch) → EnumReply z → Prop := fun z L =>
    EnumValid z L ∧ L.length < (z.size + 1) * 4 ^ s
  have houter := (((search_sound hmn C).weaken (valid' := valid₂) (fun _ _ h => h.1)).and
    ((search_resources hmn C).weaken (valid' := valid₂) (fun _ _ _ => trivial))).transcript_valid
  have himpl : ∀ z : Batch, Comp.Sound (CmpValidAt s) (fun tr L => valid₂ z L ∧
      tr.length ≤ (z.size + 1) * ((z.size + 1) * 4 ^ s) ∧
      ∀ e ∈ tr, e.1.size = s) (enumByComparator z s) := fun z =>
    (enumByComparator_sound z s).mono fun tr L h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
  refine (Comp.Sound.simulate (fun z : Batch => (z.size + 1) * ((z.size + 1) * 4 ^ s))
    (fun e => e.1.size = s) houter himpl).mono ?_
  rintro tr' out ⟨tr, ⟨⟨⟨hsome, hnone⟩, -, hlen, hshape, hfb⟩, hvalid⟩, hlen', hgood⟩
  have hsize : ∀ entry ∈ tr, entry.1.size ≤ K := by
    intro entry hentry
    obtain ⟨m', hm', hsz⟩ := hshape entry hentry
    rw [hsz, hK]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨hsome, hnone, hgood, ?_, ?_⟩
  · refine hlen'.trans ?_
    have hsum : (tr.map fun e => (e.1.size + 1) * ((e.1.size + 1) * 4 ^ s)).sum ≤
        tr.length * ((K + 1) * ((K + 1) * 4 ^ s)) := by
      have := List.sum_le_length_nsmul (tr.map fun e => (e.1.size + 1) * ((e.1.size + 1) * 4 ^ s))
        ((K + 1) * ((K + 1) * 4 ^ s)) (by
          intro x hx
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
          have := hsize e he
          gcongr)
      simpa using this
    exact hsum.trans (Nat.mul_le_mul_right _ hlen)
  · intro hshort
    by_contra hf
    obtain ⟨entry, hentry, hexp, -⟩ := hfb (by simpa using hf)
    have hlt : entry.2.length < (K + 1) * 4 ^ s := by
      have h1 := (hvalid entry hentry).2
      have h2 := hsize entry hentry
      calc entry.2.length < (entry.1.size + 1) * 4 ^ s := h1
        _ ≤ (K + 1) * 4 ^ s := Nat.mul_le_mul_right _ (by omega)
    have hlt' : (entry.2.length : ℝ) < (((K + 1) * 4 ^ s : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith

/-- **Theorem 1.2 for a fixed comparator.**  Let `cmp` be any function whose value on every batch
of exactly `s` questions differs from the true answer vector.  Then the search run against `cmp`
returns a satisfying input of the circuit or reports correctly that none exists; every comparison
is on `s` questions and at most `n (K+1)² 4^s` comparisons are made. -/
theorem searchByComparator_correct (s : ℕ) (cmp : (z : Batch) → CmpReply z)
    (hcmp : ∀ z : Batch, z.size = s → CmpValid z (cmp z)) {n m : ℕ} (hmn : m ≤ n)
    (C : ℕ → Bool) :
    (∀ y, ((searchByComparator s n m C).run cmp).answer = some y → y < 2 ^ m ∧ C y = true) ∧
    (((searchByComparator s n m C).run cmp).answer = none → ∀ x < 2 ^ m, C x = false) ∧
    (∀ entry ∈ (searchByComparator s n m C).transcript cmp, entry.1.size = s) ∧
    ((searchByComparator s n m C).transcript cmp).length ≤
      n * (((2 ^ L n) ^ 6 * (m + 1) + 1) * (((2 ^ L n) ^ 6 * (m + 1) + 1) * 4 ^ s)) := by
  have h := (searchByComparator_sound s hmn C).run cmp hcmp
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end SatEnumeration
