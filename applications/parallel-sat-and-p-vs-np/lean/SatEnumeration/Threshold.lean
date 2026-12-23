import SatEnumeration.Certificate
import SatEnumeration.Forster

/-!
# Section 5: a single threshold gate excludes an answer vector

Take a batch `z` of `s` questions with true answer vector `u`.  For every count `h` and every mask
`a ∈ 𝔽₂^s` let `Q_{h,a} = Q(h, G_a)`, where `G_a(w)` tests whether `a·w = 0`.  At the true count
the sign of the answer of `Q_{h,a}` is `χ_u(a) = (-1)^{a·u}`.

Suppose that some feature map sends the questions `Q_{h,a}` to vectors that one linear threshold
function per "length" classifies correctly.  Placing the vectors of different lengths in separate
blocks, each with a bias coordinate (`blockFeature`), one common weight vector classifies all of
them.  For each `h` and each proposed `v`, consider the system of linear inequalities

  `χ_v(a) ⟨x_{h,a}, y⟩ ≥ 1`  for all masks `a`.

* At the true count the system for `u` is feasible (`exists_margin`).
* For each `h` at most `D²` systems are feasible, by the bound for orthogonal sign patterns
  (`card_feasible_le`, from Lemma 5.1).

So the union over the counts contains `u` and has at most `(s+1) D²` members; if this is less than
`2^s`, some word lies outside, and every word outside differs from `u`.  The union is defined from
the feature vectors alone: neither the weights nor the thresholds enter.

Polynomial-time solvability of the linear systems is not part of this formalization.
-/

namespace SatEnumeration

open Finset

/-! ## Characters -/

section Characters

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `χ_v(a) = (-1)^{a·v}`. -/
def chi (v a : ι → Bool) : ℤ := ∏ i, if a i && v i then -1 else 1

omit [DecidableEq ι] in
theorem chi_eq_one_or (v a : ι → Bool) : chi v a = 1 ∨ chi v a = -1 := by
  unfold chi
  refine Finset.prod_induction _ (fun x : ℤ => x = 1 ∨ x = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _
    split_ifs <;> simp

/-- Distinct characters are orthogonal: flipping a mask bit where `v` and `v'` differ reverses the
sign of their product. -/
theorem sum_chi_mul_chi {v v' : ι → Bool} (h : v ≠ v') :
    ∑ a : ι → Bool, chi v a * chi v' a = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ v' i := Function.ne_iff.1 h
  set σ : (ι → Bool) → (ι → Bool) := fun a => Function.update a i₀ (!a i₀) with hσdef
  have hσ : Function.Involutive σ := by
    intro a
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp [hσdef]
    · simp [hσdef, Function.update_of_ne hi]
  set g : (ι → Bool) → ι → ℤ := fun a i =>
    (if a i && v i then -1 else 1) * (if a i && v' i then -1 else 1) with hg
  have hprod : ∀ a, chi v a * chi v' a = ∏ i, g a i := fun a => by
    unfold chi
    rw [← Finset.prod_mul_distrib]
  have hflip : ∀ a, ∏ i, g (σ a) i = -∏ i, g a i := by
    intro a
    rw [← Finset.mul_prod_erase univ (g (σ a)) (mem_univ i₀),
      ← Finset.mul_prod_erase univ (g a) (mem_univ i₀)]
    have hrest : ∏ i ∈ univ.erase i₀, g (σ a) i = ∏ i ∈ univ.erase i₀, g a i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp only [hg, hσdef, Function.update_of_ne hne]
    have hhead : g (σ a) i₀ = -g a i₀ := by
      simp only [hg, hσdef, Function.update_self]
      cases a i₀ <;> cases hv : v i₀ <;> cases hv' : v' i₀ <;> simp_all
    rw [hrest, hhead, neg_mul]
  have hsum : ∑ a, ∏ i, g (σ a) i = ∑ a, ∏ i, g a i :=
    Equiv.sum_comp hσ.toPerm fun a => ∏ i, g a i
  simp_rw [hprod]
  have hneg : ∑ a, ∏ i, g a i = -∑ a, ∏ i, g a i := by
    rw [← Finset.sum_neg_distrib, ← hsum]
    exact Finset.sum_congr rfl fun a _ => hflip a
  linarith

end Characters

/-! ## Feasible labellings -/

/-- The system of linear inequalities `χ_v(a) ⟨x_a, y⟩ ≥ 1` in the unknown `y` is feasible. -/
def Feasible {ι J : Type*} [Fintype ι] [Fintype J] (x : (ι → Bool) → J → ℝ) (v : ι → Bool) :
    Prop :=
  ∃ y : J → ℝ, ∀ a, 1 ≤ (chi v a : ℝ) * ∑ d, x a d * y d

/-- For fixed points `x_a` at most `D²` of the systems are feasible: one solution per feasible
system would realize the corresponding orthogonal columns on the same points. -/
theorem card_feasible_le {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (x : (ι → Bool) → J → ℝ) [DecidablePred (Feasible x)] :
    (univ.filter fun v => Feasible x v).card ≤ Fintype.card J ^ 2 := by
  classical
  set e := Fintype.equivFin J with he
  rw [← Fintype.card_subtype]
  refine forster_orthogonal_columns (ι := ι → Bool) (κ := {v // Feasible x v})
    (D := Fintype.card J) (fun a v => (chi v.1 a : ℝ)) ?_ ?_ (fun a d => x a (e.symm d))
    (fun v d => Classical.choose v.2 (e.symm d)) ?_
  · intro a v
    rcases chi_eq_one_or v.1 a with h | h <;> simp [h]
  · intro v v' hvv'
    have hne : v.1 ≠ v'.1 := fun h => hvv' (Subtype.ext h)
    have := sum_chi_mul_chi hne
    exact_mod_cast this
  · intro a v
    have hy := Classical.choose_spec v.2 a
    have hsum : ∑ d, x a (e.symm d) * Classical.choose v.2 (e.symm d) =
        ∑ d, x a d * Classical.choose v.2 d :=
      Equiv.sum_comp e.symm fun d => x a d * Classical.choose v.2 d
    rw [hsum]
    linarith

/-- **Feasibility without the weights.**  Suppose finitely many examples `x_i` with signs `±1`
are classified by a weight vector `y₀` in the sense that the sign is `+1` exactly when
`⟨x_i, y₀⟩ > 0`, and that some vector `β` has `⟨x_i, β⟩ = 1` for every example (the bias
coordinates).  Raising the threshold slightly and rescaling gives a vector with margin one on
every example. -/
theorem exists_margin {I J : Type*} [Fintype I] [Fintype J] (x : I → J → ℝ) (sgn : I → ℝ)
    (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1) (y₀ β : J → ℝ)
    (hβ : ∀ i, ∑ d, x i d * β d = 1)
    (hy₀ : ∀ i, sgn i = 1 ↔ 0 < ∑ d, x i d * y₀ d) :
    ∃ y : J → ℝ, ∀ i, 1 ≤ sgn i * ∑ d, x i d * y d := by
  classical
  -- a positive lower bound for the scores of the positive examples
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, sgn i = 1 → ε ≤ ∑ d, x i d * y₀ d := by
    by_cases hne : (univ.filter fun i => sgn i = 1).Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ (fun i => ∑ d, x i d * y₀ d) hne
      refine ⟨∑ d, x i₀ d * y₀ d, (hy₀ i₀).1 (mem_filter.1 hi₀).2, fun i hi => ?_⟩
      exact hmin i (mem_filter.2 ⟨mem_univ _, hi⟩)
    · refine ⟨1, one_pos, fun i hi => ?_⟩
      exact absurd ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩ hne
  refine ⟨fun d => 2 / ε * (y₀ d - ε / 2 * β d), fun i => ?_⟩
  have hscore : ∑ d, x i d * (2 / ε * (y₀ d - ε / 2 * β d)) =
      2 / ε * (∑ d, x i d * y₀ d) - 1 := by
    calc ∑ d, x i d * (2 / ε * (y₀ d - ε / 2 * β d))
        = ∑ d, (2 / ε * (x i d * y₀ d) - 2 / ε * (ε / 2) * (x i d * β d)) :=
          Finset.sum_congr rfl fun d _ => by ring
      _ = 2 / ε * (∑ d, x i d * y₀ d) - 2 / ε * (ε / 2) * ∑ d, x i d * β d := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 / ε * (∑ d, x i d * y₀ d) - 1 := by
          rw [hβ i]
          field_simp
  rw [hscore]
  have h2ε : 0 < 2 / ε := by positivity
  rcases hsgn i with hi | hi
  · rw [hi, one_mul]
    have hle := hεle i hi
    have : 2 / ε * ε ≤ 2 / ε * ∑ d, x i d * y₀ d := mul_le_mul_of_nonneg_left hle h2ε.le
    have h2 : 2 / ε * ε = 2 := by field_simp
    linarith
  · have hnot : ¬ 0 < ∑ d, x i d * y₀ d := by
      intro hpos
      have := (hy₀ i).2 hpos
      rw [hi] at this
      norm_num at this
    have hle : 2 / ε * (∑ d, x i d * y₀ d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2ε.le (not_lt.1 hnot)
    rw [hi]
    linarith

/-! ## Separate blocks for different lengths -/

section Blocks

variable {Λ K : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype K]

/-- The feature vector `f` of a formula of length `l`, placed in block `l` together with a bias
coordinate; all other blocks are zero. -/
def blockFeature (l : Λ) (f : K → ℝ) : Λ × Option K → ℝ := fun p =>
  if p.1 = l then (match p.2 with
    | some k => f k
    | none => 1) else 0

/-- One common vector with blocks `(w_l, -θ_l)`. -/
def blockWeights (w : Λ → K → ℝ) (θ : Λ → ℝ) : Λ × Option K → ℝ := fun p =>
  match p.2 with
  | some k => w p.1 k
  | none => -θ p.1

/-- The indicator of the bias coordinates. -/
def blockBias : Λ × Option K → ℝ := fun p =>
  match p.2 with
  | some _ => 0
  | none => 1

theorem blockFeature_dot_weights (l : Λ) (f : K → ℝ) (w : Λ → K → ℝ) (θ : Λ → ℝ) :
    ∑ p, blockFeature l f p * blockWeights w θ p = ∑ k, w l k * f k - θ l := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · rw [Fintype.sum_option]
    simp only [blockFeature, blockWeights, ite_true]
    have : ∑ k, f k * w l k = ∑ k, w l k * f k := Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this]
    ring
  · intro l' _ hl'
    simp [blockFeature, hl']
  · intro h
    exact absurd (mem_univ l) h

omit [Fintype K] in
theorem blockFeature_dot_bias [Fintype K] (l : Λ) (f : K → ℝ) :
    ∑ p, blockFeature l f p * (blockBias (Λ := Λ) (K := K)) p = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · rw [Fintype.sum_option]
    simp [blockFeature, blockBias]
  · intro l' _ hl'
    simp [blockFeature, hl']
  · intro h
    exact absurd (mem_univ l) h

end Blocks

/-! ## Excluding an answer vector -/

/-- The question `Q_{h,a} = Q(h, G_a)`, where `G_a(w)` tests whether `a·w = 0` over `𝔽₂`. -/
def parityQ (z : Batch) (h : ℕ) (a : z.ι → Bool) : Question :=
  certQ z h fun w => decide (chi w a = 1)

/-- At the true count, `2 SAT(Q_{h,a}) - 1 = (-1)^{a·u}`. -/
theorem parityQ_sat_at_true_count (z : Batch) (a : z.ι → Bool) :
    (parityQ z (weight z.truth) a).Sat ↔ chi z.truth a = 1 := by
  rw [← Question.ans_eq_true]
  unfold parityQ
  rw [certQ_ans_at_true_count]
  simp

/-- The union, over all counts `h = 0, …, s`, of the answer vectors `v` whose system of linear
inequalities on the points `Φ h a` is feasible.  It is defined from the feature vectors alone. -/
noncomputable def feasibleUnion {J : Type*} [Fintype J] (z : Batch)
    (Φ : ℕ → (z.ι → Bool) → J → ℝ) : Finset (z.ι → Bool) := by
  classical exact (range (z.size + 1)).biUnion fun h => univ.filter fun v => Feasible (Φ h) v

/-- The union has at most `(s+1) D²` members. -/
theorem card_feasibleUnion_le {J : Type*} [Fintype J] (z : Batch)
    (Φ : ℕ → (z.ι → Bool) → J → ℝ) :
    (feasibleUnion z Φ).card ≤ (z.size + 1) * Fintype.card J ^ 2 := by
  classical
  unfold feasibleUnion
  calc ((range (z.size + 1)).biUnion fun h => univ.filter fun v => Feasible (Φ h) v).card
      ≤ ∑ h ∈ range (z.size + 1), (univ.filter fun v => Feasible (Φ h) v).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _h ∈ range (z.size + 1), Fintype.card J ^ 2 :=
        Finset.sum_le_sum fun h _ => card_feasible_le (Φ h)
    _ = (z.size + 1) * Fintype.card J ^ 2 := by simp

/-- The true answer vector belongs to the union: at the true count its system is feasible. -/
theorem truth_mem_feasibleUnion {J : Type*} [Fintype J] (z : Batch)
    (Φ : ℕ → (z.ι → Bool) → J → ℝ) (y₀ β : J → ℝ)
    (hβ : ∀ h a, ∑ d, Φ h a d * β d = 1)
    (hy₀ : ∀ h a, (parityQ z h a).Sat ↔ 0 < ∑ d, Φ h a d * y₀ d) :
    z.truth ∈ feasibleUnion z Φ := by
  classical
  unfold feasibleUnion
  refine mem_biUnion.2 ⟨weight z.truth, mem_range.2 (Nat.lt_succ_of_le (weight_le_card _)), ?_⟩
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  refine exists_margin (Φ (weight z.truth)) (fun a => (chi z.truth a : ℝ)) ?_ y₀ β
    (hβ (weight z.truth)) ?_
  · intro a
    rcases chi_eq_one_or z.truth a with h | h <;> simp [h]
  · intro a
    rw [← hy₀, parityQ_sat_at_true_count]
    exact_mod_cast Iff.rfl

/-- **Excluding an answer vector (embedded form).**  If one common vector `y₀` classifies the
feature vectors of all the questions `Q_{h,a}` correctly, and `(s+1) D² < 2^s`, then some word
lies outside the union of feasible labellings, and every such word differs from the true answer
vector: it is a valid reply of a membership comparator. -/
theorem excluded_of_common_weights {J : Type*} [Fintype J] (z : Batch)
    (Φ : ℕ → (z.ι → Bool) → J → ℝ) (y₀ β : J → ℝ)
    (hβ : ∀ h a, ∑ d, Φ h a d * β d = 1)
    (hy₀ : ∀ h a, (parityQ z h a).Sat ↔ 0 < ∑ d, Φ h a d * y₀ d)
    (hsmall : (z.size + 1) * Fintype.card J ^ 2 < 2 ^ z.size) :
    (∃ v, v ∉ feasibleUnion z Φ) ∧ ∀ v, v ∉ feasibleUnion z Φ → CmpValid z v := by
  refine ⟨?_, fun v hv hvu => hv ?_⟩
  · by_contra hall
    push Not at hall
    have huniv : feasibleUnion z Φ = univ := Finset.eq_univ_iff_forall.2 hall
    have hcard := card_feasibleUnion_le z Φ
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hcard
    have : 2 ^ z.size ≤ (z.size + 1) * Fintype.card J ^ 2 := hcard
    omega
  · rw [hvu]
    exact truth_mem_feasibleUnion z Φ y₀ β hβ hy₀

/-- **Theorem 1.3, threshold assertion: excluding an answer vector without the weights.**
Let `z` be a batch of `s` questions.  Suppose the questions `Q_{h,a}` are mapped to feature
vectors `f h a ∈ ℝ^K` and to "lengths" `len h a ∈ Λ`, and that for every length `l` some real
weights `w l` and a real threshold `θ l` satisfy

  `Q_{h,a}` has a positive answer  ⟺  `⟨w_l, f(Q_{h,a})⟩ > θ_l`  (`l` the length of `Q_{h,a}`).

Let `D = |Λ| (|K| + 1)` be the dimension of the block embedding.  If `(s+1) D² < 2^s`, then some
word of `s` bits lies outside the union of feasible labellings — a set defined from the feature
vectors alone — and every such word is different from the true answer vector of `z`. -/
theorem threshold_excludes (z : Batch) {Λ K : Type} [Fintype Λ] [DecidableEq Λ] [Fintype K]
    (len : ℕ → (z.ι → Bool) → Λ) (f : ℕ → (z.ι → Bool) → K → ℝ)
    (w : Λ → K → ℝ) (θ : Λ → ℝ)
    (hthr : ∀ h a, (parityQ z h a).Sat ↔ θ (len h a) < ∑ k, w (len h a) k * f h a k)
    (hsmall : (z.size + 1) * (Fintype.card Λ * (Fintype.card K + 1)) ^ 2 < 2 ^ z.size) :
    (∃ v, v ∉ feasibleUnion z fun h a => blockFeature (len h a) (f h a)) ∧
      ∀ v, v ∉ feasibleUnion z (fun h a => blockFeature (len h a) (f h a)) → CmpValid z v := by
  refine excluded_of_common_weights z (fun h a => blockFeature (len h a) (f h a))
    (blockWeights w θ) blockBias (fun h a => blockFeature_dot_bias _ _) (fun h a => ?_) ?_
  · rw [blockFeature_dot_weights, hthr]
    exact sub_pos.symm
  · simpa [Fintype.card_prod, Fintype.card_option] using hsmall

end SatEnumeration
