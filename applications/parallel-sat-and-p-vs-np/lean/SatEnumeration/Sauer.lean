import Mathlib

/-!
# Section 4, (3) ⇒ (4): the Sauer bound for families avoiding a pattern on every `h`-subset
-/

namespace SatEnumeration

open Finset

/-- **Sauer bound.**  If on every set `I` of `h` positions some pattern is not realized by the
family `𝒱 ⊆ {0,1}^k`, then `|𝒱| ≤ ∑_{i<h} C(k,i)`. -/
theorem card_le_of_avoiding {k h : ℕ} (𝒱 : Finset (Fin k → Bool))
    (hav : ∀ I : Finset (Fin k), I.card = h →
      ∃ pat : Fin k → Bool, ∀ v ∈ 𝒱, ∃ i ∈ I, v i ≠ pat i) :
    𝒱.card ≤ ∑ i ∈ range h, k.choose i := by
  classical
  set supp : (Fin k → Bool) → Finset (Fin k) := fun v => univ.filter (fun i => v i = true)
    with hsupp
  have hinj : Function.Injective supp := by
    intro v w hvw
    funext i
    have := congrArg (fun s => i ∈ s) hvw
    simp only [hsupp, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    cases hv : v i <;> cases hw : w i <;> simp_all
  set 𝒜 := 𝒱.image supp with h𝒜
  have hcard : 𝒱.card = 𝒜.card := (card_image_of_injective _ hinj).symm
  -- no `h`-set is shattered by the support family
  have hnot : ∀ I : Finset (Fin k), I.card = h → ¬ 𝒜.Shatters I := by
    intro I hI hsh
    obtain ⟨pat, hpat⟩ := hav I hI
    obtain ⟨u, hu, hIu⟩ := hsh (filter_subset (fun i => pat i = true) I)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨i, hi, hne⟩ := hpat v hv
    have := congrArg (fun s => i ∈ s) hIu
    simp only [hsupp, mem_inter, mem_filter, mem_univ, true_and, eq_iff_iff, hi] at this
    cases hv' : v i <;> cases hp : pat i <;> simp_all
  -- hence every shattered set has fewer than `h` elements
  have hsub : 𝒜.shatterer ⊆
      (range h).biUnion (fun j => powersetCard j (univ : Finset (Fin k))) := by
    intro s hs
    rw [mem_shatterer] at hs
    refine mem_biUnion.2 ⟨#s, ?_, mem_powersetCard_univ.2 rfl⟩
    rw [mem_range]
    by_contra hle
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (not_lt.1 hle)
    exact hnot t htc (hs.mono_right hts)
  calc 𝒱.card = 𝒜.card := hcard
    _ ≤ 𝒜.shatterer.card := card_le_card_shatterer 𝒜
    _ ≤ ((range h).biUnion (fun j => powersetCard j (univ : Finset (Fin k)))).card :=
        card_le_card hsub
    _ ≤ ∑ j ∈ range h, (powersetCard j (univ : Finset (Fin k))).card := card_biUnion_le
    _ = ∑ i ∈ range h, k.choose i := by simp [card_powersetCard]

/-- The vectors that avoid the pattern excluded by a comparator on every `h`-subset of positions. -/
def avoiding {k : ℕ} (h : ℕ) (cmp : Finset (Fin k) → Fin k → Bool) : Finset (Fin k → Bool) :=
  univ.filter fun v => ∀ I : Finset (Fin k), I.card = h → ∃ i ∈ I, v i ≠ cmp I i

/-- From a membership comparator of arity `h` to a short list: the true vector `u` survives, and
at most `∑_{i<h} C(k,i)` vectors survive. -/
theorem avoiding_spec {k h : ℕ} (u : Fin k → Bool) (cmp : Finset (Fin k) → Fin k → Bool)
    (hcmp : ∀ I : Finset (Fin k), I.card = h → ∃ i ∈ I, u i ≠ cmp I i) :
    u ∈ avoiding h cmp ∧ (avoiding h cmp).card ≤ ∑ i ∈ range h, k.choose i := by
  refine ⟨mem_filter.2 ⟨mem_univ _, hcmp⟩, ?_⟩
  apply card_le_of_avoiding
  intro I hI
  exact ⟨cmp I, fun v hv => (mem_filter.1 hv).2 I hI⟩

/-- The Sauer bound is polynomial in `k` for fixed `h`. -/
theorem sum_choose_le_pow (k h : ℕ) : ∑ i ∈ range h, k.choose i ≤ (k + 1) ^ (h - 1) := by
  induction h with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    rcases m with _ | m
    · simp
    · have h1 : k.choose (m + 1) ≤ k ^ (m + 1) := Nat.choose_le_pow _ _
      have h2 : k ^ (m + 1) ≤ (k + 1) ^ m * k := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ k) m)
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc _ ≤ (k + 1) ^ m + (k + 1) ^ m * k := Nat.add_le_add ih (h1.trans h2)
        _ = (k + 1) ^ (m + 1) := by ring

end SatEnumeration
