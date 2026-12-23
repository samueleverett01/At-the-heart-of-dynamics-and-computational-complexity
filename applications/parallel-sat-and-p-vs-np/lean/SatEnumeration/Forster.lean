import Mathlib

/-!
# Lemma 5.1: a bound for orthogonal sign patterns (a case of Forster's sign-rank bound)

Let `A ∈ {-1,1}^{H×M}` have pairwise orthogonal columns, with `H ≥ 1`.  If vectors
`x_i, w_j ∈ ℝ^D` satisfy `A_ij ⟨x_i, w_j⟩ > 0` for all `i, j`, then `M ≤ D²`.

The proof averages over the nonempty row type. In the application the rows are the
`2^s` parity masks, including the zero mask.

## Proof outline

Index the columns by `Fin M` and assume `D ≤ M`.
1. Perturb `w_j ↦ w_j + ε (1, j, j², …)` so that every cyclic window of `D` consecutive
   columns is linearly independent (`exists_perturb`; the determinant is a nonzero polynomial
   in `ε` by Vandermonde, and the strict inequalities persist for small `ε`).
2. The functional `G T = D Σ_j log ‖T w_j‖² - 2M log det T` is bounded below on invertible
   `T` (`G_lower`, via a Leibniz bound on each window determinant).
3. For `T` with `G T` close to the infimum, the normalized `v_j = T w_j / ‖T w_j‖` satisfy
   `Σ_j ⟨y, v_j⟩² > M/D - ε` for all unit `y` (`near_min`; otherwise a rank-one update
   `(1 + t y yᵀ) T` would decrease `G` below its infimum).
4. With `y_i ∝ T^{-T} x_i`, project `Σ_j A_ij v_j` onto `y_i` and use column orthogonality
   (`core`), giving `(M/D - ε)² < M` for all small `ε > 0`, hence `M ≤ D²`.
-/

open Matrix Finset

namespace SatEnumeration
namespace ForsterAux

lemma dot_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma dot_self_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_self_nonneg v) (fun h => hv (dotProduct_self_eq_zero.mp h.symm))

lemma cauchy_schwarz {n : Type*} [Fintype n] (u v : n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa only [dotProduct, sq] using this

lemma det_sq_le (D : ℕ) (B : Matrix (Fin D) (Fin D) ℝ) :
    B.det ^ 2 ≤ ((D.factorial : ℝ)) ^ 2 * ∏ l, (∑ a, B a l ^ 2) := by
  have h1 : |B.det| ≤ (D.factorial : ℝ) * ∏ l, Real.sqrt (∑ a, B a l ^ 2) := by
    rw [det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ σ : Equiv.Perm (Fin D), ∏ l, Real.sqrt (∑ a, B a l ^ 2) := by
          apply Finset.sum_le_sum
          intro σ _
          rw [abs_mul, Finset.abs_prod]
          have : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [this, one_mul]
          refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
          apply Real.abs_le_sqrt
          exact Finset.single_le_sum (f := fun a => B a i ^ 2) (fun a _ => sq_nonneg _)
            (Finset.mem_univ _)
      _ = _ := by simp [Finset.sum_const, Fintype.card_perm]
  have h2 : |B.det| ^ 2 ≤ ((D.factorial : ℝ) * ∏ l, Real.sqrt (∑ a, B a l ^ 2)) ^ 2 := by
    gcongr
  rw [sq_abs, mul_pow, ← Finset.prod_pow] at h2
  convert h2 using 2
  apply Finset.prod_congr rfl
  intro l _
  rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]

/-- Cyclic window of `D` consecutive columns. -/
def window {M D : ℕ} (h : D ≤ M) (w : Fin M → Fin D → ℝ) (k : Fin M) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun d l => w (k + Fin.castLE h l) d

/-- Squared norm of `T v`. -/
def qn {D : ℕ} (T : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) : ℝ := (T *ᵥ v) ⬝ᵥ (T *ᵥ v)

/-- The functional `D · Σ log ‖T w_j‖² - 2M log det T`. -/
noncomputable def G {M D : ℕ} (w : Fin M → Fin D → ℝ) (T : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  (D : ℝ) * ∑ j, Real.log (qn T (w j)) - 2 * M * Real.log T.det

lemma window_ineq {M D : ℕ} [NeZero M] (h : D ≤ M) (w : Fin M → Fin D → ℝ) (k : Fin M)
    (T : Matrix (Fin D) (Fin D) ℝ) (hT : T.det ≠ 0) (hk : (window h w k).det ≠ 0) :
    2 * Real.log T.det + 2 * Real.log (window h w k).det ≤
      2 * Real.log D.factorial + ∑ l : Fin D, Real.log (qn T (w (k + Fin.castLE h l))) := by
  have hB := det_sq_le D (T * window h w k)
  have hcol : ∀ l, ∑ a, (T * window h w k) a l ^ 2 = qn T (w (k + Fin.castLE h l)) := by
    intro l; simp [qn, dotProduct, Matrix.mul_apply, mulVec, window, sq]
  simp_rw [hcol, det_mul] at hB
  have hne := mul_ne_zero hT hk
  have hpos : 0 < (T.det * (window h w k).det) ^ 2 := by positivity
  have hprod : ∏ l, qn T (w (k + Fin.castLE h l)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hB; linarith
  have := Real.log_le_log hpos hB
  rw [Real.log_pow, Real.log_mul hT hk, Real.log_mul (by positivity) hprod, Real.log_pow,
    Real.log_prod (fun l _ => Finset.prod_ne_zero_iff.mp hprod l (Finset.mem_univ _))] at this
  push_cast at this
  linarith

lemma G_lower {M D : ℕ} [NeZero M] (h : D ≤ M) (w : Fin M → Fin D → ℝ)
    (hw : ∀ k, (window h w k).det ≠ 0) :
    ∃ C, ∀ T : Matrix (Fin D) (Fin D) ℝ, T.det ≠ 0 → C ≤ G w T := by
  refine ⟨∑ k, 2 * Real.log (window h w k).det - 2 * M * Real.log D.factorial,
    fun T hT => ?_⟩
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => window_ineq h w k T hT (hw k))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have hshift : ∀ l : Fin D, ∑ k : Fin M, Real.log (qn T (w (k + Fin.castLE h l))) =
      ∑ j, Real.log (qn T (w j)) :=
    fun l => Fintype.sum_equiv (Equiv.addRight (Fin.castLE h l)) _ _ (fun k => rfl)
  simp only [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold G
  linarith


lemma det_rank_one {D : ℕ} (y : Fin D → ℝ) (t : ℝ) :
    (1 + t • vecMulVec y y).det = 1 + t * (y ⬝ᵥ y) := by
  have : t • vecMulVec y y = replicateCol Unit (t • y) * replicateRow Unit y := by
    ext a b; simp [vecMulVec, Matrix.mul_apply, replicateCol, replicateRow]; ring
  rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]

lemma mulVec_rank_one {D : ℕ} (y u : Fin D → ℝ) (t : ℝ) :
    (1 + t • vecMulVec y y) *ᵥ u = u + (t * (y ⬝ᵥ u)) • y := by
  ext a
  simp [add_mulVec, smul_mulVec, vecMulVec_mulVec]
  ring

lemma qn_step {D : ℕ} (T : Matrix (Fin D) (Fin D) ℝ) (y v : Fin D → ℝ) (hy : y ⬝ᵥ y = 1)
    (t : ℝ) :
    qn ((1 + t • vecMulVec y y) * T) v = qn T v + (2 * t + t ^ 2) * (y ⬝ᵥ T *ᵥ v) ^ 2 := by
  unfold qn
  rw [← mulVec_mulVec, mulVec_rank_one]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hy]
  rw [dotProduct_comm (T *ᵥ v) y]
  ring

lemma log_add_le {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    Real.log (q + a) ≤ Real.log q + a / q := by
  have h1 : Real.log ((q + a) / q) ≤ (q + a) / q - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hq.ne'] at h1
  have : (q + a) / q - 1 = a / q := by field_simp; ring
  linarith

lemma log_one_add_ge {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 ≤ Real.log (1 + t) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + t) (by linarith)
  have : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring, le_div_iff₀ (by linarith)]
    nlinarith
  linarith

lemma qn_pos {D : ℕ} {T : Matrix (Fin D) (Fin D) ℝ} (hT : T.det ≠ 0) {v : Fin D → ℝ}
    (hv : v ≠ 0) : 0 < qn T v :=
  dot_self_pos (fun h => hv (eq_zero_of_mulVec_eq_zero hT h))

lemma G_step {M D : ℕ} (w : Fin M → Fin D → ℝ) (hw0 : ∀ j, w j ≠ 0)
    (T : Matrix (Fin D) (Fin D) ℝ) (hT : T.det ≠ 0) (y : Fin D → ℝ) (hy : y ⬝ᵥ y = 1)
    (t : ℝ) (ht : 0 < t) :
    ((1 + t • vecMulVec y y) * T).det ≠ 0 ∧
    G w ((1 + t • vecMulVec y y) * T) ≤ G w T +
      (D : ℝ) * (2 * t + t ^ 2) * (∑ j, (y ⬝ᵥ T *ᵥ w j) ^ 2 / qn T (w j))
        - 2 * M * (t - t ^ 2) := by
  have hdet : ((1 + t • vecMulVec y y) * T).det = (1 + t) * T.det := by
    rw [det_mul, det_rank_one, hy, mul_one]
  have h1t : (1 + t) ≠ 0 := by positivity
  refine ⟨by rw [hdet]; exact mul_ne_zero h1t hT, ?_⟩
  have hlog : ∀ j, Real.log (qn ((1 + t • vecMulVec y y) * T) (w j)) ≤
      Real.log (qn T (w j)) + (2 * t + t ^ 2) * ((y ⬝ᵥ T *ᵥ w j) ^ 2 / qn T (w j)) := by
    intro j
    rw [qn_step T y (w j) hy t, ← mul_div_assoc]
    exact log_add_le (qn_pos hT (hw0 j)) (by positivity)
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hlog j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h2 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  have h3 : Real.log ((1 + t • vecMulVec y y) * T).det = Real.log (1 + t) + Real.log T.det := by
    rw [hdet, Real.log_mul h1t hT]
  have h5 := mul_le_mul_of_nonneg_left (log_one_add_ge ht.le)
    (by positivity : (0 : ℝ) ≤ 2 * M)
  unfold G
  rw [h3]
  linarith

lemma near_min {M D : ℕ} [NeZero M] (hD : 0 < D) (h : D ≤ M) (w : Fin M → Fin D → ℝ)
    (hw : ∀ k, (window h w k).det ≠ 0) (hw0 : ∀ j, w j ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Matrix (Fin D) (Fin D) ℝ, T.det ≠ 0 ∧ ∀ y : Fin D → ℝ, y ⬝ᵥ y = 1 →
      (M : ℝ) / D - ε < ∑ j, (y ⬝ᵥ T *ᵥ w j) ^ 2 / qn T (w j) := by
  obtain ⟨C, hC⟩ := G_lower h w hw
  set S : Set ℝ :=
    Set.range (fun T : {T : Matrix (Fin D) (Fin D) ℝ // T.det ≠ 0} => G w T.1) with hS
  have hne : S.Nonempty := ⟨_, ⟨⟨1, by simp⟩, rfl⟩⟩
  have hbdd : BddBelow S := ⟨C, by rintro _ ⟨T, rfl⟩; exact hC T.1 T.2⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set t : ℝ := D * ε / (3 * M) with ht
  have htpos : 0 < t := by positivity
  have hη : 0 < t * D * ε := by positivity
  obtain ⟨_, ⟨T, rfl⟩, hTlt⟩ := Real.lt_sInf_add_pos hne hη
  have hTlt' : G w T.1 < sInf S + t * D * ε := hTlt
  refine ⟨T.1, T.2, fun y hy => ?_⟩
  by_contra hcon
  replace hcon := not_lt.mp hcon
  obtain ⟨hdet', hG'⟩ := G_step w hw0 T.1 T.2 y hy t htpos
  have hle : sInf S ≤ G w ((1 + t • vecMulVec y y) * T.1) := csInf_le hbdd ⟨⟨_, hdet'⟩, rfl⟩
  have hDσ : (D : ℝ) * (∑ j, (y ⬝ᵥ T.1 *ᵥ w j) ^ 2 / qn T.1 (w j)) ≤ M - D * ε := by
    have := mul_le_mul_of_nonneg_left hcon hDpos.le
    rw [mul_sub, mul_div_cancel₀ _ hDpos.ne'] at this
    exact this
  have key := mul_le_mul_of_nonneg_left hDσ (by positivity : (0 : ℝ) ≤ 2 * t + t ^ 2)
  have ht2 : 3 * M * t ^ 2 = t * D * ε := by rw [ht]; field_simp
  have : 0 ≤ t ^ 2 * D * ε := by positivity
  linarith


lemma core {ι : Type*} [Fintype ι] [Nonempty ι] {M D : ℕ} [NeZero M] (hD : 0 < D)
    (h : D ≤ M) (A : ι → Fin M → ℝ) (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (horth : ∀ j j', j ≠ j' → ∑ i, A i j * A i j' = 0)
    (x : ι → Fin D → ℝ) (w : Fin M → Fin D → ℝ)
    (hpos : ∀ i j, 0 < A i j * (x i ⬝ᵥ w j)) (hw : ∀ k, (window h w k).det ≠ 0) :
    M ≤ D ^ 2 := by
  have hw0 : ∀ j, w j ≠ 0 := by
    intro j h0; have := hpos (Classical.arbitrary ι) j; simp [h0] at this
  have hA2 : ∀ i j, A i j * A i j = 1 := by
    intro i j; rcases hA i j with h | h <;> rw [h] <;> norm_num
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hH : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have key : ∀ ε : ℝ, 0 < ε → ε < (M : ℝ) / D → ((M : ℝ) / D - ε) ^ 2 < M := by
    intro ε hε hεlt
    obtain ⟨T, hT, hiso⟩ := near_min hD h w hw hw0 ε hε
    have hq : ∀ j, 0 < qn T (w j) := fun j => qn_pos hT (hw0 j)
    obtain ⟨v, hv⟩ : ∃ v : Fin M → Fin D → ℝ,
        v = fun j => (Real.sqrt (qn T (w j)))⁻¹ • (T *ᵥ w j) := ⟨_, rfl⟩
    have hvv : ∀ j, v j ⬝ᵥ v j = 1 := by
      intro j
      simp only [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have h1 := Real.sq_sqrt (hq j).le
      have h2 := Real.sqrt_pos.mpr (hq j)
      have h3 : (T *ᵥ w j) ⬝ᵥ (T *ᵥ w j) = qn T (w j) := rfl
      rw [h3]
      field_simp
      linarith
    obtain ⟨S, hS⟩ : ∃ S : ι → Fin D → ℝ, S = fun i => ∑ j, A i j • v j := ⟨_, rfl⟩
    have hlow : ∀ i, ((M : ℝ) / D - ε) ^ 2 < S i ⬝ᵥ S i := by
      intro i
      obtain ⟨z, hz⟩ : ∃ z : Fin D → ℝ, z = x i ᵥ* T⁻¹ := ⟨_, rfl⟩
      have hzu : ∀ j, z ⬝ᵥ (T *ᵥ w j) = x i ⬝ᵥ w j := by
        intro j
        rw [hz, dotProduct_mulVec, vecMul_vecMul,
          nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT), vecMul_one]
      have hz0 : z ≠ 0 := by
        intro h0
        have := hpos i 0
        rw [← hzu, h0, zero_dotProduct, mul_zero] at this
        exact lt_irrefl _ this
      have hzz := dot_self_pos hz0
      have hsz := Real.sqrt_pos.mpr hzz
      obtain ⟨y, hy⟩ : ∃ y : Fin D → ℝ, y = (Real.sqrt (z ⬝ᵥ z))⁻¹ • z := ⟨_, rfl⟩
      have hyy : y ⬝ᵥ y = 1 := by
        rw [hy]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have h1 := Real.sq_sqrt hzz.le
        field_simp
        linarith
      have hterm : ∀ j, (y ⬝ᵥ T *ᵥ w j) ^ 2 / qn T (w j) ≤ A i j * (y ⬝ᵥ v j) := by
        intro j
        have hsq := Real.sqrt_pos.mpr (hq j)
        have hc : y ⬝ᵥ v j = (Real.sqrt (qn T (w j)))⁻¹ * (y ⬝ᵥ T *ᵥ w j) := by
          simp [hv, dotProduct_smul]
        have hc2 : (y ⬝ᵥ v j) ^ 2 = (y ⬝ᵥ T *ᵥ w j) ^ 2 / qn T (w j) := by
          rw [hc, mul_pow, inv_pow, Real.sq_sqrt (hq j).le]; ring
        have hcs : (y ⬝ᵥ v j) ^ 2 ≤ 1 := by
          have := cauchy_schwarz y (v j); rw [hyy, hvv, one_mul] at this; exact this
        have hyu : y ⬝ᵥ T *ᵥ w j = (Real.sqrt (z ⬝ᵥ z))⁻¹ * (x i ⬝ᵥ w j) := by
          rw [← hzu, hy, smul_dotProduct, smul_eq_mul]
        have hAc : 0 < A i j * (y ⬝ᵥ v j) := by
          rw [hc, hyu]
          have e : A i j * ((Real.sqrt (qn T (w j)))⁻¹ * ((Real.sqrt (z ⬝ᵥ z))⁻¹ *
              (x i ⬝ᵥ w j))) = (Real.sqrt (qn T (w j)))⁻¹ * (Real.sqrt (z ⬝ᵥ z))⁻¹ *
              (A i j * (x i ⬝ᵥ w j)) := by ring
          rw [e]
          exact mul_pos (mul_pos (inv_pos.mpr hsq) (inv_pos.mpr hsz)) (hpos i j)
        rw [← hc2]
        have hp2 : (A i j * (y ⬝ᵥ v j)) ^ 2 = (y ⬝ᵥ v j) ^ 2 := by
          rw [mul_pow, sq (A i j), hA2, one_mul]
        have hp1 : A i j * (y ⬝ᵥ v j) ≤ 1 := by nlinarith
        nlinarith
      have hsum : ∑ j, (y ⬝ᵥ T *ᵥ w j) ^ 2 / qn T (w j) ≤ y ⬝ᵥ S i := by
        rw [hS, dotProduct_sum]
        simp only [dotProduct_smul, smul_eq_mul]
        exact Finset.sum_le_sum fun j _ => hterm j
      have h1 := hiso y hyy
      have h2 : 0 < (M : ℝ) / D - ε := by linarith
      have h3 := cauchy_schwarz y (S i)
      rw [hyy, one_mul] at h3
      have h4 : ((M : ℝ) / D - ε) ^ 2 < (y ⬝ᵥ S i) ^ 2 :=
        pow_lt_pow_left₀ (lt_of_lt_of_le h1 hsum) h2.le two_ne_zero
      linarith
    have hsumS : ∑ i, S i ⬝ᵥ S i = Fintype.card ι * M := by
      have hexp : ∀ i, S i ⬝ᵥ S i = ∑ j, ∑ j', (A i j * A i j') * (v j ⬝ᵥ v j') := by
        intro i
        rw [hS]
        simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j' _
        rw [dotProduct_comm]; ring
      simp only [hexp]
      rw [Finset.sum_comm]
      have hj : ∀ j, ∑ i, ∑ j', A i j * A i j' * (v j ⬝ᵥ v j') = Fintype.card ι := by
        intro j
        rw [Finset.sum_comm, Finset.sum_eq_single j]
        · simp [hA2, hvv]
        · intro j' _ hj'
          rw [← Finset.sum_mul, horth j j' (Ne.symm hj'), zero_mul]
        · simp
      simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlow i)
    rw [hsumS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact lt_of_mul_lt_mul_left this hH.le
  by_contra hcon
  have hlt : (D : ℝ) ^ 2 < M := by exact_mod_cast (not_le.mp hcon)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M / D := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have ha2 : (M : ℝ) < a ^ 2 := by
    rw [ha, div_pow, lt_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (a ^ 2 - M) / (2 * a) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact div_pos (by linarith) (by positivity)
  have hεa : ε < a := by rw [hε, div_lt_iff₀ (by positivity)]; nlinarith
  have := key ε hε0 (ha ▸ hεa)
  rw [← ha] at this
  have hid : (a - ε) ^ 2 = M + ε ^ 2 := by rw [hε]; field_simp; ring
  nlinarith [sq_nonneg ε]

lemma window_vandermonde_det {M D : ℕ} [NeZero M] (h : D ≤ M) (k : Fin M) :
    (window h (fun j d => ((j : ℕ) : ℝ) ^ (d : ℕ)) k).det ≠ 0 := by
  have : window h (fun j d => ((j : ℕ) : ℝ) ^ (d : ℕ)) k =
      (vandermonde (fun l : Fin D => (((k + Fin.castLE h l : Fin M) : ℕ) : ℝ)))ᵀ := by
    ext d l; simp [window, vandermonde]
  rw [this, det_transpose, det_vandermonde_ne_zero_iff]
  intro l l' hll'
  have h1 := hll'
  simp only [Nat.cast_inj] at h1
  have h2 : k + Fin.castLE h l = k + Fin.castLE h l' := Fin.ext h1
  exact Fin.castLE_injective h (add_left_cancel h2)

lemma exists_perturb {ι : Type*} [Fintype ι] {M D : ℕ} [NeZero M] (h : D ≤ M)
    (A : ι → Fin M → ℝ) (x : ι → Fin D → ℝ) (w : Fin M → Fin D → ℝ)
    (hpos : ∀ i j, 0 < A i j * (x i ⬝ᵥ w j)) :
    ∃ w' : Fin M → Fin D → ℝ, (∀ i j, 0 < A i j * (x i ⬝ᵥ w' j)) ∧
      ∀ k, (window h w' k).det ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : Fin M → Fin D → ℝ,
      m = fun (j : Fin M) (d : Fin D) => ((j : ℕ) : ℝ) ^ (d : ℕ) :=
    ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin M → Polynomial ℝ, p = fun k =>
      det ((Polynomial.X : Polynomial ℝ) • (window h m k).map Polynomial.C +
        (window h w k).map Polynomial.C) := ⟨_, rfl⟩
  have hp0 : ∀ k, p k ≠ 0 := by
    intro k h0
    have := Polynomial.coeff_det_X_add_C_card (window h m k) (window h w k)
    rw [Fintype.card_fin] at this
    have h1 : (p k).coeff D = (window h m k).det := by rw [hp]; exact this
    rw [h0, Polynomial.coeff_zero] at h1
    exact (hm ▸ window_vandermonde_det h k) h1.symm
  have hpeval : ∀ k (ε : ℝ), (p k).eval ε = (window h (fun j => w j + ε • m j) k).det := by
    intro k ε
    rw [hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext d l
    simp [window, RingHom.mapMatrix_apply]
    ring
  have hev : ∀ᶠ ε in nhds (0 : ℝ), ∀ i j, 0 < A i j * (x i ⬝ᵥ (w j + ε • m j)) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hf : ∀ ε : ℝ, A i j * (x i ⬝ᵥ (w j + ε • m j)) =
        A i j * (x i ⬝ᵥ w j) + ε * (A i j * (x i ⬝ᵥ m j)) := by
      intro ε; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [hf]
    have hc : Continuous fun ε : ℝ => A i j * (x i ⬝ᵥ w j) + ε * (A i j * (x i ⬝ᵥ m j)) := by
      fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.eventually_const_lt (hpos i j)
  obtain ⟨ε0, hε0, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ε, hεmem, hεF⟩ := (Set.Ioo_infinite hε0).exists_notMem_finset
    (Finset.univ.biUnion fun k => (p k).roots.toFinset)
  refine ⟨fun j => w j + ε • m j, hball ?_, fun k hk => hεF ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos hεmem.1]; exact hεmem.2
  · rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hp0 k), Polynomial.IsRoot, hpeval]
    exact hk

end ForsterAux

/-- **Lemma 5.1** (`lem:orth`).  Rows are indexed by `ι`, columns by `κ`. -/
theorem forster_orthogonal_columns {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] {D : ℕ}
    (A : ι → κ → ℝ) (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (horth : ∀ j j', j ≠ j' → ∑ i, A i j * A i j' = 0)
    (x : ι → Fin D → ℝ) (w : κ → Fin D → ℝ)
    (hpos : ∀ i j, 0 < A i j * ∑ d, x i d * w j d) :
    Fintype.card κ ≤ D ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have : IsEmpty κ := ⟨fun j => by have := hpos (Classical.arbitrary ι) j; simp at this⟩
    simp [Fintype.card_eq_zero]
  by_cases hMD : Fintype.card κ ≤ D
  · exact hMD.trans (Nat.le_self_pow two_ne_zero D)
  have h : D ≤ Fintype.card κ := (not_le.mp hMD).le
  have : NeZero (Fintype.card κ) := ⟨by omega⟩
  let e := Fintype.equivFin κ
  obtain ⟨w', hw'pos, hw'det⟩ := ForsterAux.exists_perturb h (fun i k => A i (e.symm k)) x
    (fun k => w (e.symm k)) (fun i k => hpos i (e.symm k))
  exact ForsterAux.core hD h (fun i k => A i (e.symm k)) (fun i k => hA _ _)
    (fun k k' hkk' => horth _ _ (e.symm.injective.ne hkk')) x w' hw'pos hw'det

end SatEnumeration
