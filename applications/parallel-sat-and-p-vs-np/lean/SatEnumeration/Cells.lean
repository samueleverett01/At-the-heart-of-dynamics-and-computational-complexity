import Mathlib

/-!
# Lemma 2.1: a family of cells

Inputs of a circuit with `m` input bits are modelled as natural numbers `x < 2^m` (bit `i` of the
input is `x.testBit i`).  An input is cut into blocks of `w` bits (its base-`2^w` digits, the last
block being padded with zeros), the blocks are read as elements of a field `F` with `2^w`
elements, and the input becomes the polynomial `P_x = ∑ p_j X^j`.

For `a, v ∈ F` the cell `(a,v)` consists of the inputs with `P_x(a) = v`.
-/

open Polynomial

namespace SatEnumeration

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## The polynomial form of the lemma -/

/-- **Lemma 2.1** (`lem:cells`), polynomial form.  Among distinct polynomials `P_i`, `i ∈ A`, of
degree at most `d` with `(|A| - 1) d < q/2`, each one takes a value different from all the others
at more than half of the arguments. -/
theorem card_separating {ι : Type*} [DecidableEq ι] (A : Finset ι) (P : ι → F[X]) (d : ℕ)
    (hinj : Set.InjOn P A) (hdeg : ∀ i ∈ A, (P i).natDegree ≤ d)
    (hsmall : 2 * ((A.card - 1) * d) < Fintype.card F) {i : ι} (hi : i ∈ A) :
    Fintype.card F <
      2 * (univ.filter fun a : F => ∀ j ∈ A, j ≠ i → (P j).eval a ≠ (P i).eval a).card := by
  classical
  set good := univ.filter fun a : F => ∀ j ∈ A, j ≠ i → (P j).eval a ≠ (P i).eval a with hgood
  set agree : ι → Finset F := fun j => univ.filter fun a : F => (P j).eval a = (P i).eval a
    with hagree
  set bad := (A.erase i).biUnion agree with hbad
  -- each other polynomial agrees with `P i` at no more than `d` arguments
  have hagree_card : ∀ j ∈ A.erase i, (agree j).card ≤ d := by
    intro j hj
    obtain ⟨hji, hjA⟩ := Finset.mem_erase.1 hj
    have hne : P j - P i ≠ 0 := by
      intro h
      exact hji (hinj hjA hi (sub_eq_zero.1 h))
    have hsub : (agree j).val ⊆ (P j - P i).roots := by
      intro a ha
      have ha' : a ∈ agree j := ha
      rw [hagree, Finset.mem_filter] at ha'
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, ha'.2, sub_self]
    calc (agree j).card ≤ (P j - P i).natDegree := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ max (P j).natDegree (P i).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ d := max_le (hdeg j hjA) (hdeg i hi)
  have hbad_card : bad.card ≤ (A.card - 1) * d := by
    calc bad.card ≤ ∑ j ∈ A.erase i, (agree j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ A.erase i, d := Finset.sum_le_sum hagree_card
      _ = (A.card - 1) * d := by simp [Finset.card_erase_of_mem hi]
  -- every argument is good or bad
  have hcover : (univ : Finset F) ⊆ good ∪ bad := by
    intro a _
    by_cases ha : a ∈ good
    · exact Finset.mem_union_left _ ha
    · refine Finset.mem_union_right _ ?_
      rw [hgood, Finset.mem_filter] at ha
      simp only [Finset.mem_univ, true_and, not_forall, not_not] at ha
      obtain ⟨j, hjA, hji, hj⟩ := ha
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_erase.2 ⟨hji, hjA⟩, by simp [hagree, hj]⟩
  have hq : Fintype.card F ≤ good.card + bad.card := by
    calc Fintype.card F = (univ : Finset F).card := Finset.card_univ.symm
      _ ≤ (good ∪ bad).card := Finset.card_le_card hcover
      _ ≤ good.card + bad.card := Finset.card_union_le _ _
  omega

/-! ## Blocks and the encoding of inputs -/

variable {w : ℕ}

/-- The field element with the given `w`-bit code. -/
def toF (e : F ≃ Fin (2 ^ w)) (d : ℕ) : F :=
  e.symm ⟨d % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

/-- The `w`-bit code of a field element. -/
def ofF (e : F ≃ Fin (2 ^ w)) (a : F) : ℕ := (e a : ℕ)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem ofF_lt (e : F ≃ Fin (2 ^ w)) (a : F) : ofF e a < 2 ^ w := (e a).2

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem toF_ofF (e : F ≃ Fin (2 ^ w)) (a : F) : toF e (ofF e a) = a := by
  unfold toF ofF
  have : (⟨(e a : ℕ) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ : Fin (2 ^ w)) = e a :=
    Fin.ext (Nat.mod_eq_of_lt (e a).2)
  rw [this, Equiv.symm_apply_apply]

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem ofF_toF (e : F ≃ Fin (2 ^ w)) (d : ℕ) : ofF e (toF e d) = d % 2 ^ w := by
  simp [toF, ofF]

/-- The value `P_x(a)`, where the input `x` is read as `r` blocks of `w` bits, low block first:
`P_x(a) = p_0 + a (p_1 + a (p_2 + ⋯))`. -/
def encEval (e : F ≃ Fin (2 ^ w)) : ℕ → ℕ → F → F
  | 0, _, _ => 0
  | r + 1, x, a => toF e (x % 2 ^ w) + a * encEval e r (x / 2 ^ w) a

/-- The polynomial `P_x = ∑_{j<r} p_j X^j`. -/
noncomputable def encPoly (e : F ≃ Fin (2 ^ w)) : ℕ → ℕ → F[X]
  | 0, _ => 0
  | r + 1, x => C (toF e (x % 2 ^ w)) + X * encPoly e r (x / 2 ^ w)

omit [Fintype F] [DecidableEq F] in
theorem encPoly_eval (e : F ≃ Fin (2 ^ w)) (r x : ℕ) (a : F) :
    (encPoly e r x).eval a = encEval e r x a := by
  induction r generalizing x with
  | zero => simp [encPoly, encEval]
  | succ r ih => simp [encPoly, encEval, ih]

omit [Fintype F] [DecidableEq F] in
theorem encPoly_natDegree_le (e : F ≃ Fin (2 ^ w)) (r x : ℕ) :
    (encPoly e r x).natDegree ≤ r - 1 := by
  cases r with
  | zero => simp [encPoly]
  | succ r =>
    induction r generalizing x with
    | zero => simp [encPoly]
    | succ r ih =>
      rw [encPoly]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have := ih (x / 2 ^ w)
      simp only [Polynomial.natDegree_X, Nat.add_sub_cancel] at this ⊢
      omega

omit [Fintype F] [DecidableEq F] in
/-- The encoding is injective. -/
theorem encPoly_injOn (e : F ≃ Fin (2 ^ w)) (r : ℕ) {x y : ℕ} (hx : x < (2 ^ w) ^ r)
    (hy : y < (2 ^ w) ^ r) (h : encPoly e r x = encPoly e r y) : x = y := by
  induction r generalizing x y with
  | zero => simp at hx hy; omega
  | succ r ih =>
    rw [encPoly, encPoly] at h
    have h0 : toF e (x % 2 ^ w) = toF e (y % 2 ^ w) := by
      have := congrArg (Polynomial.eval 0) h
      simpa using this
    have hmod : x % 2 ^ w = y % 2 ^ w := by
      have := congrArg (ofF e) h0
      simpa [Nat.mod_mod] using this
    have hrest : encPoly e r (x / 2 ^ w) = encPoly e r (y / 2 ^ w) := by
      rw [h0] at h
      exact mul_left_cancel₀ Polynomial.X_ne_zero (add_left_cancel h)
    have hdiv : x / 2 ^ w = y / 2 ^ w := by
      apply ih _ _ hrest
      · exact Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hx)
      · exact Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hy)
    rw [← Nat.div_add_mod x (2 ^ w), ← Nat.div_add_mod y (2 ^ w), hmod, hdiv]

/-- The number `r = ⌈m/w⌉` of blocks of an `m`-bit input. -/
def blocks (w m : ℕ) : ℕ := (m + w - 1) / w

theorem le_mul_blocks {w : ℕ} (hw : 0 < w) (m : ℕ) : m ≤ w * blocks w m := by
  unfold blocks
  have h1 := Nat.div_add_mod (m + w - 1) w
  have h2 := Nat.mod_lt (m + w - 1) hw
  omega

theorem mul_blocks_pred_lt {w : ℕ} (hw : 0 < w) {m : ℕ} (hm : 0 < m) :
    w * (blocks w m - 1) < m := by
  unfold blocks
  have h1 := Nat.div_add_mod (m + w - 1) w
  have h2 : w * ((m + w - 1) / w - 1) = w * ((m + w - 1) / w) - w := by
    rw [Nat.mul_sub, mul_one]
  have h3 : w ≤ w * ((m + w - 1) / w) := by
    have : 1 ≤ (m + w - 1) / w := (Nat.one_le_div_iff hw).2 (by omega)
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * ((m + w - 1) / w) := Nat.mul_le_mul_left _ this
  omega

theorem blocks_mono (w : ℕ) {m m' : ℕ} (h : m' ≤ m) : blocks w m' ≤ blocks w m := by
  unfold blocks
  exact Nat.div_le_div_right (by omega)

theorem two_pow_le_blocks {w : ℕ} (hw : 0 < w) (m : ℕ) : 2 ^ m ≤ (2 ^ w) ^ blocks w m := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (le_mul_blocks hw m)

/-! ## Cells of a set of inputs -/

/-- The occupied cells of a set `S` of inputs read as `r` blocks: the pairs `(a,v)` with
`P_x(a) = v` for some `x ∈ S`. -/
def occupiedCells (e : F ≃ Fin (2 ^ w)) (r : ℕ) (S : Finset ℕ) : Finset (F × F) :=
  univ.filter fun c => ∃ x ∈ S, encEval e r x c.1 = c.2

/-- **Lemma 2.1 (1).**  If the solution set has at most `t` elements, every solution is alone in
some cell. -/
theorem exists_isolating_cell (e : F ≃ Fin (2 ^ w)) (r t : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < (2 ^ w) ^ r) (hcard : S.card ≤ t)
    (hsep : 2 * ((t - 1) * (r - 1)) < Fintype.card F) {x : ℕ} (hx : x ∈ S) :
    ∃ a : F, ∀ y ∈ S, encEval e r y a = encEval e r x a → y = x := by
  have hsmall : 2 * ((S.card - 1) * (r - 1)) < Fintype.card F :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) hsep
  have hinj : Set.InjOn (encPoly e r) S := fun y hy z hz h =>
    encPoly_injOn e r (hS y hy) (hS z hz) h
  have := card_separating S (encPoly e r) (r - 1) hinj
    (fun y _ => encPoly_natDegree_le e r y) hsmall hx
  have hpos : 0 < (univ.filter fun a : F =>
      ∀ j ∈ S, j ≠ x → (encPoly e r j).eval a ≠ (encPoly e r x).eval a).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter] at ha
  refine ⟨a, fun y hy hyx => ?_⟩
  by_contra hne
  exact ha.2 y hy hne (by rw [encPoly_eval, encPoly_eval, hyx])

/-- **Lemma 2.1 (2).**  If the solution set has at least `t` elements, at least `q t / 2` cells
are occupied. -/
theorem card_occupiedCells (e : F ≃ Fin (2 ^ w)) (r t : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < (2 ^ w) ^ r) (hcard : t ≤ S.card)
    (hsep : 2 * ((t - 1) * (r - 1)) < Fintype.card F) :
    Fintype.card F * t ≤ 2 * (occupiedCells e r S).card := by
  classical
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hcard
  -- the arguments at which `x` is separated from the other chosen solutions
  set good : ℕ → Finset F := fun x => univ.filter fun a : F =>
    ∀ j ∈ S', j ≠ x → (encPoly e r j).eval a ≠ (encPoly e r x).eval a with hgood
  -- the cells of `x` over these arguments
  set G : ℕ → Finset (F × F) := fun x => (good x).image fun a => (a, encEval e r x a) with hG
  have hinj : Set.InjOn (encPoly e r) S' := fun y hy z hz h =>
    encPoly_injOn e r (hS y (hS'S hy)) (hS z (hS'S hz)) h
  have hgood_card : ∀ x ∈ S', Fintype.card F < 2 * (good x).card := by
    intro x hx
    exact card_separating S' (encPoly e r) (r - 1) hinj
      (fun y _ => encPoly_natDegree_le e r y) (by rw [hS'card]; exact hsep) hx
  have hG_card : ∀ x, (G x).card = (good x).card := by
    intro x
    apply Finset.card_image_of_injective
    intro a b hab
    exact (Prod.ext_iff.1 hab).1
  have hdisj : (S' : Set ℕ).PairwiseDisjoint G := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro c hcx hcy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hcx
    obtain ⟨b, hb, hbc⟩ := Finset.mem_image.1 hcy
    obtain ⟨rfl, hval⟩ := Prod.ext_iff.1 hbc
    rw [hgood, Finset.mem_filter] at ha
    exact ha.2 y hy (Ne.symm hxy) (by rw [encPoly_eval, encPoly_eval]; exact hval)
  have hsub : S'.biUnion G ⊆ occupiedCells e r S := by
    intro c hc
    obtain ⟨x, hx, hcx⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hcx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hS'S hx, rfl⟩
  have hsum : Fintype.card F * t ≤ ∑ x ∈ S', 2 * (G x).card := by
    calc Fintype.card F * t = ∑ _x ∈ S', Fintype.card F := by simp [hS'card, mul_comm]
      _ ≤ ∑ x ∈ S', 2 * (G x).card :=
          Finset.sum_le_sum fun x hx => by rw [hG_card]; exact (hgood_card x hx).le
  calc Fintype.card F * t ≤ ∑ x ∈ S', 2 * (G x).card := hsum
    _ = 2 * (S'.biUnion G).card := by rw [Finset.card_biUnion hdisj, Finset.mul_sum]
    _ ≤ 2 * (occupiedCells e r S).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

end SatEnumeration
