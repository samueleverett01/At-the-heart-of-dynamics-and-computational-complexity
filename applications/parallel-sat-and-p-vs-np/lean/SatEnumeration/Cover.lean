import Mathlib

/-!
# Lemma 2.2: one small cover for a whole list of dense tables

A *table* is a set of positions (those marked one).  Given a list of tables, the greedy procedure
repeatedly picks a position lying in as many still-uncovered tables as possible.  If every table
has density at least `c/e`, each step removes at least a fraction `c/e` of the uncovered tables,
so after `k` steps at most `H (1 - c/e)^k` remain.
-/

namespace SatEnumeration

open Finset

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The number of tables in the list with a one at position `p`. -/
def hitCount (ts : List (Finset U)) (p : U) : ℕ := ts.countP fun T => p ∈ T

/-- A position with a one in as many of the tables as possible (`none` only if there are no
positions at all). -/
noncomputable def bestPos (ts : List (Finset U)) : Option U :=
  (univ : Finset U).toList.argmax (hitCount ts)

/-- The greedy cover with a budget of `k` positions, in the order chosen.  It stops early once
every table is covered. -/
noncomputable def greedyCover : ℕ → List (Finset U) → List U
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, T :: ts =>
    match bestPos (T :: ts) with
    | none => []
    | some p => p :: greedyCover k ((T :: ts).filter fun T' => p ∉ T')

/-- The tables still uncovered when the greedy procedure stops. -/
noncomputable def greedyRest : ℕ → List (Finset U) → List (Finset U)
  | 0, ts => ts
  | _ + 1, [] => []
  | k + 1, T :: ts =>
    match bestPos (T :: ts) with
    | none => T :: ts
    | some p => greedyRest k ((T :: ts).filter fun T' => p ∉ T')

theorem greedyCover_length_le (k : ℕ) (ts : List (Finset U)) : (greedyCover k ts).length ≤ k := by
  induction k generalizing ts with
  | zero => simp [greedyCover]
  | succ k ih =>
    cases ts with
    | nil => simp [greedyCover]
    | cons T ts =>
      rw [greedyCover]
      cases bestPos (T :: ts) with
      | none => simp
      | some p => simpa using ih _

/-- Every table is either hit by the greedy cover or among the tables left over. -/
theorem hit_or_mem_greedyRest (k : ℕ) (ts : List (Finset U)) {T : Finset U} (hT : T ∈ ts) :
    (∃ p ∈ greedyCover k ts, p ∈ T) ∨ T ∈ greedyRest k ts := by
  induction k generalizing ts with
  | zero => exact Or.inr (by simpa [greedyRest] using hT)
  | succ k ih =>
    cases ts with
    | nil => simp at hT
    | cons T₀ ts =>
      rw [greedyCover, greedyRest]
      cases hb : bestPos (T₀ :: ts) with
      | none => exact Or.inr hT
      | some p =>
        by_cases hp : p ∈ T
        · exact Or.inl ⟨p, by simp, hp⟩
        · have hT' : T ∈ (T₀ :: ts).filter fun T' => p ∉ T' := by
            simp only [List.mem_filter, decide_eq_true_eq]
            exact ⟨hT, hp⟩
          rcases ih _ hT' with ⟨p', hp', hp'T⟩ | h
          · exact Or.inl ⟨p', List.mem_cons_of_mem _ hp', hp'T⟩
          · exact Or.inr h

theorem sum_hitCount (ts : List (Finset U)) :
    ∑ p, hitCount ts p = (ts.map Finset.card).sum := by
  induction ts with
  | nil => simp [hitCount]
  | cons T ts ih =>
    have h : ∀ p, hitCount (T :: ts) p = (if p ∈ T then 1 else 0) + hitCount ts p := by
      intro p
      unfold hitCount
      rw [List.countP_cons]
      by_cases hp : p ∈ T <;> simp [hp, add_comm]
    simp only [h, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    simp

theorem bestPos_spec [Nonempty U] (ts : List (Finset U)) :
    ∃ p, bestPos ts = some p ∧ ∀ p', hitCount ts p' ≤ hitCount ts p := by
  unfold bestPos
  cases h : (univ : Finset U).toList.argmax (hitCount ts) with
  | none =>
    rw [List.argmax_eq_none] at h
    have : (univ : Finset U).toList ≠ [] := by
      simp
    exact absurd h this
  | some p =>
    exact ⟨p, rfl, fun p' => List.le_of_mem_argmax (by simp) h⟩

/-- One greedy step: if every table has density at least `c/e`, the best position lies in at
least a fraction `c/e` of the tables. -/
theorem filter_bestPos_length [Nonempty U] {c e : ℕ} (ts : List (Finset U))
    (hd : ∀ T ∈ ts, c * Fintype.card U ≤ e * T.card) {p : U}
    (hp : ∀ p', hitCount ts p' ≤ hitCount ts p) :
    e * (ts.filter fun T => p ∉ T).length ≤ (e - c) * ts.length := by
  have hN : 0 < Fintype.card U := Fintype.card_pos
  -- the total number of ones is at least `c/e · N · H`
  have h1 : c * Fintype.card U * ts.length ≤ e * (ts.map Finset.card).sum := by
    clear hp
    induction ts with
    | nil => simp
    | cons T ts ih =>
      have hT := hd T (by simp)
      have hts := ih (fun T' hT' => hd T' (List.mem_cons_of_mem _ hT'))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      nlinarith
  -- the best position does at least as well as the average
  have h2 : (ts.map Finset.card).sum ≤ Fintype.card U * hitCount ts p := by
    rw [← sum_hitCount]
    calc ∑ p', hitCount ts p' ≤ ∑ _p' : U, hitCount ts p := Finset.sum_le_sum fun p' _ => hp p'
      _ = Fintype.card U * hitCount ts p := by simp [Finset.card_univ]
  have h3 : c * ts.length ≤ e * hitCount ts p := by
    have : Fintype.card U * (c * ts.length) ≤ Fintype.card U * (e * hitCount ts p) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left this hN
  have h4 : (ts.filter fun T => p ∉ T).length + hitCount ts p = ts.length := by
    unfold hitCount
    clear hp hd h1 h2 h3
    induction ts with
    | nil => simp
    | cons T ts ih =>
      by_cases hpT : p ∈ T
      · simp only [List.filter_cons, List.countP_cons, hpT, not_true_eq_false, decide_false,
          Bool.false_eq_true, ite_false, decide_true, ite_true, List.length_cons]
        omega
      · simp only [List.filter_cons, List.countP_cons, hpT, not_false_eq_true, decide_true,
          ite_true, decide_false, Bool.false_eq_true, ite_false, List.length_cons]
        omega
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  nlinarith

/-- After `k` greedy steps at most `H (1 - c/e)^k` tables remain uncovered. -/
theorem greedyRest_length [Nonempty U] {c e : ℕ} (k : ℕ) (ts : List (Finset U))
    (hd : ∀ T ∈ ts, c * Fintype.card U ≤ e * T.card) :
    e ^ k * (greedyRest k ts).length ≤ (e - c) ^ k * ts.length := by
  induction k generalizing ts with
  | zero => simp [greedyRest]
  | succ k ih =>
    cases ts with
    | nil => simp [greedyRest]
    | cons T ts =>
      obtain ⟨p, hp, hbest⟩ := bestPos_spec (T :: ts)
      rw [greedyRest, hp]
      have hstep := filter_bestPos_length (T :: ts) hd hbest
      have hrec := ih ((T :: ts).filter fun T' => p ∉ T')
        (fun T' hT' => hd T' (List.mem_of_mem_filter hT'))
      calc e ^ (k + 1) * (greedyRest k ((T :: ts).filter fun T' => p ∉ T')).length
          = e * (e ^ k * (greedyRest k ((T :: ts).filter fun T' => p ∉ T')).length) := by ring
        _ ≤ e * ((e - c) ^ k * ((T :: ts).filter fun T' => p ∉ T').length) :=
            Nat.mul_le_mul_left _ hrec
        _ = (e - c) ^ k * (e * ((T :: ts).filter fun T' => p ∉ T').length) := by ring
        _ ≤ (e - c) ^ k * ((e - c) * (T :: ts).length) := Nat.mul_le_mul_left _ hstep
        _ = (e - c) ^ (k + 1) * (T :: ts).length := by ring

/-- **Lemma 2.2** (`lem:cover`), counting form.  If each of the `H` tables has density at least
`c/e` and `H (e-c)^k < e^k`, the greedy procedure with budget `k` covers every table. -/
theorem greedyCover_hits [Nonempty U] {c e k : ℕ} (ts : List (Finset U))
    (hd : ∀ T ∈ ts, c * Fintype.card U ≤ e * T.card)
    (hk : ts.length * (e - c) ^ k < e ^ k) :
    ∀ T ∈ ts, ∃ p ∈ greedyCover k ts, p ∈ T := by
  intro T hT
  rcases hit_or_mem_greedyRest k ts hT with h | h
  · exact h
  · exfalso
    have hlen : 1 ≤ (greedyRest k ts).length := List.length_pos_of_mem h
    have := greedyRest_length (c := c) (e := e) k ts hd
    nlinarith [Nat.mul_le_mul_left (e ^ k) hlen]

/-- The numerical condition of Lemma 2.2: `H e^{-B/2} < 1` gives `H (1 - 1/(2B))^{B²} < 1`. -/
theorem cover_condition_of_exp {B H : ℕ} (hB : 0 < B)
    (hH : (H : ℝ) * Real.exp (-(B : ℝ) / 2) < 1) :
    H * (2 * B - 1) ^ (B ^ 2) < (2 * B) ^ (B ^ 2) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h2B : (0 : ℝ) < 2 * B := by positivity
  -- `1 - 1/(2B) ≤ exp (-1/(2B))`
  have hstep : (2 * (B : ℝ) - 1) / (2 * B) ≤ Real.exp (-(1 / (2 * (B : ℝ)))) := by
    have := Real.add_one_le_exp (-(1 / (2 * (B : ℝ))))
    have heq : (2 * (B : ℝ) - 1) / (2 * B) = -(1 / (2 * (B : ℝ))) + 1 := by
      field_simp
      ring
    rw [heq]
    exact this
  have hnn : (0 : ℝ) ≤ (2 * (B : ℝ) - 1) / (2 * B) := by
    apply div_nonneg _ h2B.le
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hpow : ((2 * (B : ℝ) - 1) / (2 * B)) ^ (B ^ 2) ≤ Real.exp (-(B : ℝ) / 2) := by
    calc ((2 * (B : ℝ) - 1) / (2 * B)) ^ (B ^ 2)
        ≤ Real.exp (-(1 / (2 * (B : ℝ)))) ^ (B ^ 2) := pow_le_pow_left₀ hnn hstep _
      _ = Real.exp (-(B : ℝ) / 2) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          field_simp
  have hreal : (H : ℝ) * (2 * (B : ℝ) - 1) ^ (B ^ 2) < (2 * (B : ℝ)) ^ (B ^ 2) := by
    have hpos : (0 : ℝ) < (2 * (B : ℝ)) ^ (B ^ 2) := by positivity
    have : (H : ℝ) * ((2 * (B : ℝ) - 1) / (2 * B)) ^ (B ^ 2) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg H)) hH
    rw [div_pow, ← mul_div_assoc, div_lt_one hpos] at this
    exact this
  have hcast : ((2 * B - 1 : ℕ) : ℝ) = 2 * (B : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have : ((H * (2 * B - 1) ^ (B ^ 2) : ℕ) : ℝ) < (((2 * B) ^ (B ^ 2) : ℕ) : ℝ) := by
    push_cast
    rw [hcast]
    exact hreal
  exact_mod_cast this

/-- **Lemma 2.2** (`lem:cover`) with the parameters of the paper.  There are `q² = B⁶` positions;
each of the `H` retained tables has at least `q t / 2 = B⁵/2` ones; if `H e^{-B/2} < 1`, the greedy
procedure finds a cover with at most `t = B²` positions. -/
theorem greedyCover_hits_of_exp [Nonempty U] {B : ℕ} (hB : 0 < B)
    (hU : Fintype.card U = (B ^ 3) ^ 2) (ts : List (Finset U))
    (hd : ∀ T ∈ ts, B ^ 3 * B ^ 2 ≤ 2 * T.card)
    (hH : (ts.length : ℝ) * Real.exp (-(B : ℝ) / 2) < 1) :
    (greedyCover (B ^ 2) ts).length ≤ B ^ 2 ∧ ∀ T ∈ ts, ∃ p ∈ greedyCover (B ^ 2) ts, p ∈ T := by
  refine ⟨greedyCover_length_le _ _, greedyCover_hits (c := 1) (e := 2 * B) ts ?_ ?_⟩
  · intro T hT
    have := hd T hT
    rw [hU]
    calc 1 * (B ^ 3) ^ 2 = B * (B ^ 3 * B ^ 2) := by ring
      _ ≤ B * (2 * T.card) := Nat.mul_le_mul_left _ this
      _ = 2 * B * T.card := by ring
  · exact cover_condition_of_exp hB hH

end SatEnumeration
