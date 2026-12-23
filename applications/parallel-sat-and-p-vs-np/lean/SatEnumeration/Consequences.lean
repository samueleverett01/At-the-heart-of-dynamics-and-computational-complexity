import SatEnumeration.Certificate
import SatEnumeration.Sauer

/-!
# Section 4 and the function classes: the combinatorial steps

The implications between the five hypotheses are compositions of the two searches (Theorems 1.1
and 1.2) with a few elementary steps, which are proved here:

* (2) ⇒ (3): a selector excludes the pattern in which only the unchosen position is positive;
* (3) ⇒ (4): avoiding the patterns excluded by a comparator on all `h`-subsets of `k` target words
  leaves at most `∑_{i<h} C(k,i)` vectors (Sauer), and applying the output functions of the
  reductions to these vectors gives a list containing the true source answers;
* (4) ⇒ (5): a list with fewer than `2^s` entries misses a word, and a missing word on `s`
  positions, extended arbitrarily, differs from the true answer vector;
* the query arguments in the proof of Theorem 1.1: a computation with `d` adaptive yes/no queries
  has at most `2^d` leaves, one of which is the true output; conversely binary search over a list
  sorted by decreasing number of ones finds the true answer vector with `⌈log₂ |L|⌉` adaptive
  NP-questions.
-/

namespace SatEnumeration

open Finset

universe u w

/-! ## (4) ⇒ (5): a missing word is a valid reply of a comparator -/

/-- A list of fewer than `2^s` words of `s` bits misses a word. -/
theorem exists_not_mem_of_length_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (ι → Bool)) (h : L.length < 2 ^ Fintype.card ι) : ∃ v, v ∉ L := by
  by_contra hall
  push Not at hall
  have h1 : (Finset.univ : Finset (ι → Bool)).card ≤ L.toFinset.card :=
    Finset.card_le_card fun v _ => List.mem_toFinset.2 (hall v)
  have h2 := List.toFinset_card_le L
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at h1
  omega

/-- A word missing from a list that contains the true answer vector differs from it. -/
theorem cmpValid_of_not_mem {z : Batch} {L : EnumReply z} (hL : EnumValid z L) {v : z.ι → Bool}
    (hv : v ∉ L) : CmpValid z v := by
  intro h
  subst h
  exact hv hL

/-- The sub-batch on the positions selected by `f` (for instance the first `s` positions). -/
def Batch.comap (z : Batch) {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → z.ι) : Batch where
  ι := κ
  q := fun j => z.q (f j)

theorem Batch.comap_truth (z : Batch) {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → z.ι) :
    (z.comap f).truth = fun j => z.truth (f j) := rfl

/-- A vector excluded on a sub-batch stays excluded however it is extended to the whole batch. -/
theorem cmpValid_of_comap (z : Batch) {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → z.ι)
    {v : z.ι → Bool} (hv : CmpValid (z.comap f) fun j => v (f j)) : CmpValid z v := by
  intro h
  subst h
  exact hv rfl

/-- **(4) ⇒ (5).**  Given a list for the sub-batch on `s` positions with fewer than `2^s` entries
that contains its true answer vector, some word of `s` bits is missing from the list, and every
vector of the whole batch whose restriction is missing differs from the true answer vector. -/
theorem comparator_of_short_list (z : Batch) {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : κ → z.ι) (hf : Function.Injective f) (L : EnumReply (z.comap f))
    (hL : EnumValid (z.comap f) L) (hlen : L.length < 2 ^ Fintype.card κ) :
    (∃ v : z.ι → Bool, (fun j => v (f j)) ∉ L) ∧
      ∀ v : z.ι → Bool, (fun j => v (f j)) ∉ L → CmpValid z v := by
  refine ⟨?_, fun v hv => cmpValid_of_comap z f (cmpValid_of_not_mem hL hv)⟩
  obtain ⟨y, hy⟩ := exists_not_mem_of_length_lt (ι := κ) L hlen
  refine ⟨Function.extend f y fun _ => false, ?_⟩
  have hext : (fun j => Function.extend f y (fun _ => false) (f j)) = y :=
    funext fun j => hf.extend_apply _ _ j
  rwa [hext]

/-! ## (2) ⇒ (3): a selector excludes a pattern on every pair -/

/-- A selector for a set `A`: of two given words it chooses the first (`true`) or the second
(`false`), and if either belongs to `A` then the chosen one does. -/
def IsSelector {X : Type*} (A : X → Prop) (sel : X → X → Bool) : Prop :=
  ∀ x y, A x ∨ A y → A (if sel x y then x else y)

/-- The pattern in which only the unchosen position is positive. -/
def selectorPattern {X : Type*} (sel : X → X → Bool) (x y : X) : Bool × Bool :=
  (!sel x y, sel x y)

/-- A selector excludes the pattern in which only the unchosen position is positive: the set is
membership comparable on pairs. -/
theorem selectorPattern_ne {X : Type*} {A : X → Prop} [DecidablePred A] {sel : X → X → Bool}
    (hsel : IsSelector A sel) (x y : X) :
    selectorPattern sel x y ≠ (decide (A x), decide (A y)) := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [selectorPattern] at h1 h2
  have h3 := hsel x y
  cases hs : sel x y <;> simp_all

/-! ## (3) ⇒ (4): from a comparator on the target words to a list of source answers -/

/-- **(3) ⇒ (4).**  Let `u` be the membership vector of `k` target words (the queries of all the
reductions on a batch `z` of source questions, concatenated), and let `out i` be the output
function of the reduction for the source question `i`.  Suppose a comparator excludes, for every
set `I` of `h` positions, a pattern `cmp I` on `I`.  Then the vectors avoiding all these patterns,
mapped through the output functions, form a list of at most `(k+1)^{h-1}` proposals that contains
the true answer vector of `z`: one proposal gives all source answers correctly at once. -/
theorem enum_of_comparator_on_targets (z : Batch) {k h : ℕ} (u : Fin k → Bool)
    (out : z.ι → (Fin k → Bool) → Bool) (hout : ∀ i, z.truth i = out i u)
    (cmp : Finset (Fin k) → Fin k → Bool)
    (hcmp : ∀ I : Finset (Fin k), I.card = h → ∃ i ∈ I, u i ≠ cmp I i) :
    EnumValid z ((avoiding h cmp).toList.map fun v i => out i v) ∧
      ((avoiding h cmp).toList.map fun v i => out i v).length ≤ (k + 1) ^ (h - 1) := by
  obtain ⟨hmem, hcard⟩ := avoiding_spec u cmp hcmp
  refine ⟨List.mem_map.2 ⟨u, Finset.mem_toList.2 hmem, funext fun i => (hout i).symm⟩, ?_⟩
  rw [List.length_map, Finset.length_toList]
  exact hcard.trans (sum_choose_le_pow k h)

/-! ## The query argument: few adaptive queries give a short list -/

namespace Comp

variable {Q : Type u} {R : Type w}

/-- The outputs at all leaves of a computation with yes/no queries, on true and false reply
paths alike. -/
def leaves : Comp Q (fun _ => Bool) R → List R
  | done r => [r]
  | ask _ k => leaves (k false) ++ leaves (k true)

/-- The largest number of queries on a reply path. -/
def depth : Comp Q (fun _ => Bool) R → ℕ
  | done _ => 0
  | ask _ k => max (depth (k false)) (depth (k true)) + 1

/-- The output of the run against any oracle is among the leaf outputs. -/
theorem run_mem_leaves (o : Q → Bool) (c : Comp Q (fun _ => Bool) R) : c.run o ∈ c.leaves := by
  induction c with
  | done r => simp [run, leaves]
  | ask q k ih =>
    show run o (k (o q)) ∈ leaves (k false) ++ leaves (k true)
    rw [List.mem_append]
    cases hb : o q
    · exact Or.inl (ih false)
    · exact Or.inr (ih true)

/-- A computation with at most `d` adaptive yes/no queries has at most `2^d` leaf outputs. -/
theorem length_leaves_le (c : Comp Q (fun _ => Bool) R) : c.leaves.length ≤ 2 ^ c.depth := by
  induction c with
  | done r => simp [leaves, depth]
  | ask q k ih =>
    show (leaves (k false) ++ leaves (k true)).length ≤
      2 ^ (max (depth (k false)) (depth (k true)) + 1)
    rw [List.length_append, pow_succ]
    have h1 := (ih false).trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (le_max_left (depth (k false)) (depth (k true))))
    have h2 := (ih true).trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (le_max_right (depth (k false)) (depth (k true))))
    omega

/-- Every run asks at most `depth` queries. -/
theorem length_transcript_le_depth (o : Q → Bool) (c : Comp Q (fun _ => Bool) R) :
    (c.transcript o).length ≤ c.depth := by
  induction c with
  | done r => simp [transcript, depth]
  | ask q k ih =>
    show (transcript o (k (o q))).length + 1 ≤ max (depth (k false)) (depth (k true)) + 1
    have h1 := le_max_left (depth (k false)) (depth (k true))
    have h2 := le_max_right (depth (k false)) (depth (k true))
    cases hb : o q
    · have := ih false
      omega
    · have := ih true
      omega

end Comp

/-! ## The converse: a list gives the answer vector with logarithmically many NP questions -/

/-- Binary search for a point `r` of `(lo, hi]` with `P r` and not `P (r - 1)`, by yes/no queries
`ask j` about `P j`. -/
def bsearch {Q : Type u} (ask : ℕ → Q) : ℕ → ℕ → ℕ → Comp Q (fun _ => Bool) ℕ
  | 0, _, hi => .done hi
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      .ask (ask ((lo + hi) / 2)) fun b =>
        match b with
        | true => bsearch ask fuel lo ((lo + hi) / 2)
        | false => bsearch ask fuel ((lo + hi) / 2) hi
    else .done hi

theorem bsearch_sound {Q : Type u} (ask : ℕ → Q) (P : ℕ → Prop) (fuel lo hi : ℕ)
    (hlo : ¬ P lo) (hhi : P hi) (hlt : lo < hi) (hfuel : hi - lo ≤ 2 ^ fuel) :
    Comp.Sound (fun (q : Q) (b : Bool) => ∀ j, q = ask j → (b = true ↔ P j))
      (fun tr r => tr.length ≤ fuel ∧ P r ∧ ¬ P (r - 1) ∧ lo < r ∧ r ≤ hi)
      (bsearch ask fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [bsearch, Comp.sound_done]
    rw [pow_zero] at hfuel
    have hhi' : hi = lo + 1 := by omega
    subst hhi'
    exact ⟨le_rfl, hhi, by simpa using hlo, by omega, le_rfl⟩
  | succ fuel ih =>
    rw [bsearch]
    split_ifs with hgap
    · rw [Comp.sound_ask]
      intro b hb
      have hmid := hb _ rfl
      rw [pow_succ] at hfuel
      cases b
      · have hnp : ¬ P ((lo + hi) / 2) := by simpa using hmid
        refine (ih ((lo + hi) / 2) hi hnp hhi (by omega) (by omega)).mono ?_
        rintro tr r ⟨hlen, hr, hr', h1, h2⟩
        exact ⟨by simp only [List.length_cons]; omega, hr, hr', by omega, h2⟩
      · have hp : P ((lo + hi) / 2) := hmid.1 rfl
        refine (ih lo ((lo + hi) / 2) hlo hp (by omega) (by omega)).mono ?_
        rintro tr r ⟨hlen, hr, hr', h1, h2⟩
        exact ⟨by simp only [List.length_cons]; omega, hr, hr', h1, by omega⟩
    · rw [Comp.sound_done]
      have hhi' : hi = lo + 1 := by omega
      subst hhi'
      exact ⟨by simp, hhi, by simpa using hlo, by omega, le_rfl⟩

/-- An entry is *feasible* for a batch if every position marked one has a positive answer. -/
def Batch.Certifiable (z : Batch) (v : z.ι → Bool) : Prop := ∀ i, v i = true → (z.q i).Sat

/-- The true answer vector is feasible. -/
theorem Batch.certifiable_truth (z : Batch) : z.Certifiable z.truth := fun _ hi =>
  (Question.ans_eq_true _).1 hi

theorem weight_mono {ι : Type*} [Fintype ι] {v u : ι → Bool}
    (hle : ∀ i, v i = true → u i = true) : weight v ≤ weight u := by
  unfold weight
  refine Finset.card_le_card fun i hi => ?_
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, hle i hi.2⟩

/-- Every feasible entry is coordinatewise at most the true vector, so a feasible entry with at
least as many ones is the true vector. -/
theorem Batch.Certifiable.eq_truth {z : Batch} {v : z.ι → Bool} (hv : z.Certifiable v)
    (hw : weight z.truth ≤ weight v) : v = z.truth := by
  have hle : ∀ i, v i = true → z.truth i = true := fun i hi =>
    (Question.ans_eq_true _).2 (hv i hi)
  exact eq_of_le_of_weight_eq hle (le_antisymm (weight_mono hle) hw)

/-- The NP-question "one of the first `j` entries of the list is feasible".  A witness consists
of the index of an entry and, for every position of the batch, an optional witness for the
question at that position. -/
def prefixQ (z : Batch) (T : List (z.ι → Bool)) (j : ℕ) : Question where
  W := Fin T.length × ((i : z.ι) → Option (z.q i).W)
  pred := fun x =>
    decide ((x.1 : ℕ) < j) &&
      decide (∀ i, T.get x.1 i = true → ∃ a, x.2 i = some a ∧ (z.q i).pred a = true)

theorem prefixQ_sat (z : Batch) (T : List (z.ι → Bool)) (j : ℕ) :
    (prefixQ z T j).Sat ↔ ∃ idx : Fin T.length, (idx : ℕ) < j ∧ z.Certifiable (T.get idx) := by
  classical
  have hsat : (prefixQ z T j).Sat ↔
      ∃ x : Fin T.length × ((i : z.ι) → Option (z.q i).W),
        (decide ((x.1 : ℕ) < j) &&
          decide (∀ i, T.get x.1 i = true → ∃ a, x.2 i = some a ∧ (z.q i).pred a = true)) = true :=
    Iff.rfl
  rw [hsat]
  constructor
  · rintro ⟨⟨idx, asg⟩, hx⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hj, hasg⟩ := hx
    refine ⟨idx, hj, fun i hi => ?_⟩
    obtain ⟨a, -, ha⟩ := hasg i hi
    exact ⟨a, ha⟩
  · rintro ⟨idx, hj, hcert⟩
    refine ⟨⟨idx, fun i =>
      if hi : T.get idx i = true then some (Classical.choose (hcert i hi)) else none⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hj, fun i hi => ?_⟩
    exact ⟨Classical.choose (hcert i hi), by simp [hi], Classical.choose_spec (hcert i hi)⟩

/-- Binary search for the first feasible entry of a list. -/
def findTruth (z : Batch) (T : List (z.ι → Bool)) :
    Comp Question (fun _ => Bool) (Option (z.ι → Bool)) :=
  (bsearch (prefixQ z T) (Nat.clog 2 T.length) 0 T.length).bind fun r => .done T[r - 1]?

/-- In a list sorted by decreasing number of ones that contains the true answer vector, the first
feasible entry is the true answer vector, and binary search finds it with at most `⌈log₂ |T|⌉`
adaptive NP-questions, each answered truthfully. -/
theorem findTruth_sound (z : Batch) (T : List (z.ι → Bool)) (hT : z.truth ∈ T)
    (hsorted : T.Pairwise fun a b => weight b ≤ weight a) :
    Comp.Sound (fun (q : Question) (b : Bool) => b = q.ans)
      (fun tr r => r = some z.truth ∧ tr.length ≤ Nat.clog 2 T.length) (findTruth z T) := by
  obtain ⟨t, ht⟩ := List.mem_iff_get.1 hT
  have hmono : ∀ j j', j ≤ j' → (prefixQ z T j).Sat → (prefixQ z T j').Sat := by
    intro j j' hjj' h
    obtain ⟨idx, hidx, hc⟩ := (prefixQ_sat z T j).1 h
    exact (prefixQ_sat z T j').2 ⟨idx, by omega, hc⟩
  have hP0 : ¬ (prefixQ z T 0).Sat := by
    intro h
    obtain ⟨idx, h0, -⟩ := (prefixQ_sat z T 0).1 h
    omega
  have hPt : (prefixQ z T ((t : ℕ) + 1)).Sat :=
    (prefixQ_sat z T _).2 ⟨t, Nat.lt_succ_self _, by rw [ht]; exact z.certifiable_truth⟩
  have hPN : (prefixQ z T T.length).Sat := hmono _ _ t.2 hPt
  have hpos : 0 < T.length := lt_of_le_of_lt (Nat.zero_le _) t.2
  have hfuel : T.length - 0 ≤ 2 ^ Nat.clog 2 T.length := by
    simpa using Nat.le_pow_clog (by norm_num) T.length
  unfold findTruth
  refine Comp.Sound.bind ((bsearch_sound (prefixQ z T) (fun j => (prefixQ z T j).Sat)
    (Nat.clog 2 T.length) 0 T.length hP0 hPN hpos hfuel).weaken ?_) ?_
  · rintro q b rfl j rfl
    exact Question.ans_eq_true _
  · rintro tr r ⟨hlen, hr, hr', hr0, hrN⟩
    rw [Comp.sound_done]
    refine ⟨?_, by simpa using hlen⟩
    obtain ⟨idx, hidx, hcert⟩ := (prefixQ_sat z T r).1 hr
    have hidx' : (idx : ℕ) = r - 1 := by
      by_contra hne
      exact hr' ((prefixQ_sat z T (r - 1)).2 ⟨idx, by omega, hcert⟩)
    have hle : r - 1 ≤ t := by
      by_contra hgt
      exact hr' (hmono ((t : ℕ) + 1) (r - 1) (by omega) hPt)
    have hw : weight z.truth ≤ weight (T.get idx) := by
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · have h2 : T.get idx = z.truth := by
          rw [show idx = t from Fin.ext (hidx'.trans heq)]
          exact ht
        exact le_of_eq (by rw [h2])
      · have h3 := List.pairwise_iff_get.1 hsorted idx t (Fin.lt_def.2 (by omega))
        rwa [ht] at h3
    have hfinal : T.get idx = z.truth := hcert.eq_truth hw
    rw [← hfinal, ← hidx']
    simp

/-- The entries of a list sorted by decreasing number of ones. -/
def sortByWeight {ι : Type*} [Fintype ι] (L : List (ι → Bool)) : List (ι → Bool) :=
  L.mergeSort fun a b => decide (weight b ≤ weight a)

theorem sortByWeight_spec {ι : Type*} [Fintype ι] (L : List (ι → Bool)) :
    (∀ v, v ∈ sortByWeight L ↔ v ∈ L) ∧ (sortByWeight L).length = L.length ∧
      (sortByWeight L).Pairwise fun a b => weight b ≤ weight a := by
  refine ⟨fun v => (List.mergeSort_perm L _).mem_iff, List.length_mergeSort L, ?_⟩
  refine (List.pairwise_mergeSort (le := fun a b : ι → Bool => decide (weight b ≤ weight a))
    ?_ ?_ L).imp fun h => of_decide_eq_true h
  · intro a b c h1 h2
    simp only [decide_eq_true_eq] at *
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- **From a list to logarithmically many queries** (proof of Theorem 1.1, converse direction).
Given a list `L` that contains the true answer vector of the batch `z`, sort it by decreasing
number of ones and binary search for the first feasible entry. -/
def fsatByQueries (z : Batch) (L : EnumReply z) :
    Comp Question (fun _ => Bool) (Option (z.ι → Bool)) :=
  findTruth z (sortByWeight L)

/-- The procedure returns the true answer vector of the batch, using at most `⌈log₂ |L|⌉`
adaptive NP-questions. -/
theorem fsatByQueries_sound (z : Batch) (L : EnumReply z) (hL : EnumValid z L) :
    Comp.Sound (fun (q : Question) (b : Bool) => b = q.ans)
      (fun tr r => r = some z.truth ∧ tr.length ≤ Nat.clog 2 L.length) (fsatByQueries z L) := by
  obtain ⟨hmem, hlen, hsorted⟩ := sortByWeight_spec L
  have h := findTruth_sound z (sortByWeight L) ((hmem _).2 hL) hsorted
  rw [hlen] at h
  exact h

end SatEnumeration
