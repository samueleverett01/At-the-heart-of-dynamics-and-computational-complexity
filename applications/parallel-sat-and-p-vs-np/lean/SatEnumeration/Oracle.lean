import Mathlib

/-!
# Deterministic computations with an oracle, and NP-style questions

The paper's hypotheses are of the form "some algorithm answers every batch of SAT instances
with a list containing the true answer vector" (or "with a vector different from the true one").
The algorithms it constructs treat that algorithm as a black box, and their correctness uses
nothing but the stated property of each reply.

We model this directly.  A `Comp Q A R` is a deterministic strategy tree: it either stops with a
result, or asks a query `q : Q` and continues according to the reply `a : A q`.  `Comp.Sound valid
post c` says that along *every* branch on which each reply was `valid` for its query, the final
result and the transcript of the run satisfy `post`.  Replies at different nodes are quantified
independently, so the adversary is fully adaptive: false list entries need satisfy no consistency
conditions between calls.

Running times are not modelled.  What is recorded is the transcript, from which the number and the
shape of the queries can be read off.
-/

namespace SatEnumeration

universe u v w w'

/-- A deterministic computation with oracle access: queries of type `Q`, replies to `q` of type
`A q`, results of type `R`. -/
inductive Comp (Q : Type u) (A : Q → Type v) (R : Type w) : Type (max u v w)
  | done : R → Comp Q A R
  | ask : (q : Q) → (A q → Comp Q A R) → Comp Q A R

namespace Comp

variable {Q : Type u} {A : Q → Type v} {R : Type w}

/-- Run a computation against a fixed oracle. -/
def run (o : (q : Q) → A q) : Comp Q A R → R
  | done r => r
  | ask q k => run o (k (o q))

/-- The queries and replies of the run against a fixed oracle, in order. -/
def transcript (o : (q : Q) → A q) : Comp Q A R → List (Σ q, A q)
  | done _ => []
  | ask q k => ⟨q, o q⟩ :: transcript o (k (o q))

/-- `Sound valid post c`: on every branch of `c` along which each reply `a` to a query `q`
satisfied `valid q a`, the transcript `tr` and the result `r` satisfy `post tr r`. -/
def Sound (valid : (q : Q) → A q → Prop) :
    (List (Σ q, A q) → R → Prop) → Comp Q A R → Prop
  | post, done r => post [] r
  | post, ask q k => ∀ a, valid q a → Sound valid (fun tr r => post (⟨q, a⟩ :: tr) r) (k a)

@[simp] theorem sound_done (valid : (q : Q) → A q → Prop) (post : List (Σ q, A q) → R → Prop)
    (r : R) : Sound valid post (done r) ↔ post [] r := Iff.rfl

@[simp] theorem sound_ask (valid : (q : Q) → A q → Prop) (post : List (Σ q, A q) → R → Prop)
    (q : Q) (k : A q → Comp Q A R) :
    Sound valid post (ask q k) ↔
      ∀ a, valid q a → Sound valid (fun tr r => post (⟨q, a⟩ :: tr) r) (k a) := Iff.rfl

theorem Sound.mono {valid : (q : Q) → A q → Prop} {post post' : List (Σ q, A q) → R → Prop}
    {c : Comp Q A R} (h : Sound valid post c) (hpost : ∀ tr r, post tr r → post' tr r) :
    Sound valid post' c := by
  induction c generalizing post post' with
  | done r => exact hpost _ _ h
  | ask q k ih => exact fun a ha => ih a (h a ha) (fun tr r => hpost _ r)

/-- A property that holds for all replies holds in particular for the valid ones. -/
theorem Sound.weaken {valid valid' : (q : Q) → A q → Prop} {post : List (Σ q, A q) → R → Prop}
    {c : Comp Q A R} (h : Sound valid post c) (hv : ∀ q a, valid' q a → valid q a) :
    Sound valid' post c := by
  induction c generalizing post with
  | done r => exact h
  | ask q k ih => exact fun a ha => ih a (h a (hv q a ha))

theorem Sound.and {valid : (q : Q) → A q → Prop} {post post' : List (Σ q, A q) → R → Prop}
    {c : Comp Q A R} (h : Sound valid post c) (h' : Sound valid post' c) :
    Sound valid (fun tr r => post tr r ∧ post' tr r) c := by
  induction c generalizing post post' with
  | done r => exact ⟨h, h'⟩
  | ask q k ih => exact fun a ha => ih a (h a ha) (h' a ha)

/-- Along a branch with valid replies, every entry of the transcript is valid. -/
theorem Sound.transcript_valid {valid : (q : Q) → A q → Prop}
    {post : List (Σ q, A q) → R → Prop} {c : Comp Q A R} (h : Sound valid post c) :
    Sound valid (fun tr r => post tr r ∧ ∀ e ∈ tr, valid e.1 e.2) c := by
  induction c generalizing post with
  | done r => exact ⟨h, by simp⟩
  | ask q k ih =>
    intro a ha
    refine (ih a (h a ha)).mono ?_
    rintro tr r ⟨hpost, hvalid⟩
    refine ⟨hpost, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ha
    · exact hvalid e he

/-- A sound computation run against any oracle all of whose replies are valid ends in a
state satisfying the postcondition. -/
theorem Sound.run {valid : (q : Q) → A q → Prop} {post : List (Σ q, A q) → R → Prop}
    {c : Comp Q A R} (h : Sound valid post c) (o : (q : Q) → A q) (ho : ∀ q, valid q (o q)) :
    post (transcript o c) (run o c) := by
  induction c generalizing post with
  | done r => exact h
  | ask q k ih => exact ih (o q) (h (o q) (ho q))

/-- Sequential composition. -/
def bind {R' : Type w'} (c : Comp Q A R) (f : R → Comp Q A R') : Comp Q A R' :=
  match c with
  | done r => f r
  | ask q k => ask q fun a => (k a).bind f

theorem Sound.bind {R' : Type w'} {valid : (q : Q) → A q → Prop}
    {post₁ : List (Σ q, A q) → R → Prop} {post : List (Σ q, A q) → R' → Prop}
    {c : Comp Q A R} {f : R → Comp Q A R'} (h : Sound valid post₁ c)
    (hf : ∀ tr₁ r, post₁ tr₁ r → Sound valid (fun tr₂ r' => post (tr₁ ++ tr₂) r') (f r)) :
    Sound valid post (c.bind f) := by
  induction c generalizing post₁ post with
  | done r => simpa [Comp.bind] using hf [] r h
  | ask q k ih =>
    intro a ha
    exact ih a (h a ha) (fun tr₁ r hr => by simpa using hf _ r hr)

/-- Replace the oracle of a computation by a procedure that itself uses another oracle. -/
def simulate {Q' : Type u} {A' : Q' → Type v} (impl : (q : Q) → Comp Q' A' (A q)) :
    Comp Q A R → Comp Q' A' R
  | done r => done r
  | ask q k => (impl q).bind fun a => simulate impl (k a)

/-- Soundness of `simulate`: if every `impl q` produces a valid reply to `q` using at most `N q`
inner queries, all of which satisfy `good`, then the simulated computation satisfies the
postcondition of the original one, makes at most `∑ N q` inner queries over the outer transcript,
and only asks `good` inner queries. -/
theorem Sound.simulate {Q' : Type u} {A' : Q' → Type v}
    {valid : (q : Q) → A q → Prop} {valid' : (q : Q') → A' q → Prop}
    {post : List (Σ q, A q) → R → Prop} {c : Comp Q A R}
    {impl : (q : Q) → Comp Q' A' (A q)} (N : Q → ℕ) (good : (Σ q, A' q) → Prop)
    (h : Sound valid post c)
    (himpl : ∀ q, Sound valid' (fun tr a => valid q a ∧ tr.length ≤ N q ∧ ∀ e ∈ tr, good e)
      (impl q)) :
    Sound valid' (fun tr' r => ∃ tr, post tr r ∧
      tr'.length ≤ (tr.map fun e => N e.1).sum ∧ ∀ e ∈ tr', good e) (Comp.simulate impl c) := by
  induction c generalizing post with
  | done r => exact (sound_done _ _ _).2 ⟨[], h, by simp, by simp⟩
  | ask q k ih =>
    refine Sound.bind (himpl q) ?_
    rintro tr₁ a ⟨ha, hlen, hgood⟩
    refine (ih a (h a ha)).mono ?_
    rintro tr₂ r ⟨tr, hpost, hlen₂, hgood₂⟩
    refine ⟨⟨q, a⟩ :: tr, hpost, ?_, ?_⟩
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hgood e he
      · exact hgood₂ e he

end Comp

/-! ## Questions and batches -/

/-- An NP-style question: "is there a witness `w : W` accepted by `pred`?"  The witness space is
finite and the acceptance test is Boolean, as for a formula and its assignments. -/
structure Question : Type 1 where
  /-- The witness space. -/
  W : Type
  [fintype : Fintype W]
  /-- The acceptance test. -/
  pred : W → Bool

attribute [instance] Question.fintype

/-- The question has a positive answer (the "formula" is satisfiable). -/
def Question.Sat (Q : Question) : Prop := ∃ w, Q.pred w = true

/-- The true answer bit. -/
noncomputable def Question.ans (Q : Question) : Bool := by
  classical exact decide Q.Sat

@[simp] theorem Question.ans_eq_true (Q : Question) : Q.ans = true ↔ Q.Sat := by
  classical simp [Question.ans]

@[simp] theorem Question.ans_eq_false (Q : Question) : Q.ans = false ↔ ¬ Q.Sat := by
  classical simp [Question.ans]

/-- A batch of questions, indexed by a finite type (a `k`-tuple is the case `ι = Fin k`). -/
structure Batch : Type 1 where
  /-- The positions of the batch. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  /-- The question at each position. -/
  q : ι → Question

attribute [instance] Batch.fintype Batch.decEq

/-- The number of questions in the batch. -/
def Batch.size (z : Batch) : ℕ := Fintype.card z.ι

/-- The true answer vector `FSAT(z)`. -/
noncomputable def Batch.truth (z : Batch) : z.ι → Bool := fun i => (z.q i).ans

/-- Replies of an enumerator: a list of proposed answer vectors. -/
abbrev EnumReply (z : Batch) : Type := List (z.ι → Bool)

/-- A reply of an enumerator is valid if the list contains the true answer vector.  Nothing is
assumed about the other entries. -/
def EnumValid (z : Batch) (L : EnumReply z) : Prop := z.truth ∈ L

/-- Replies of a membership comparator: one proposed answer vector. -/
abbrev CmpReply (z : Batch) : Type := z.ι → Bool

/-- A reply of a membership comparator is valid if it differs from the true answer vector. -/
def CmpValid (z : Batch) (y : CmpReply z) : Prop := y ≠ z.truth

/-- Validity for a comparator of arity `s`: the reply is required to differ from the true answer
vector only when the batch has exactly `s` questions.  On batches of any other size nothing is
assumed. -/
def CmpValidAt (s : ℕ) (z : Batch) (y : CmpReply z) : Prop := z.size = s → CmpValid z y

theorem CmpValid.at {z : Batch} {y : CmpReply z} (h : CmpValid z y) (s : ℕ) : CmpValidAt s z y :=
  fun _ => h

end SatEnumeration
