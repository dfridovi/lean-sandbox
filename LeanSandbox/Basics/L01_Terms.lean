/-
# Lesson 1: Terms, types, and propositions-as-types

Run this file with `lake env lean LeanSandbox/Basics/L01_Terms.lean`, or open it in VS Code
with the `lean4` extension and watch the "Lean Infoview" as you move the cursor.

Everything in Lean is a *term*, and every term has a *type*. `#check` shows the type of a term,
`#eval` runs it. If you know Scheme, think "S-expressions with a type checker";
if you know Julia, think "multiple dispatch's strict, statically-checked cousin".
-/

import Mathlib

/-! ## 1. Programs: functions on data -/

#check (2 : Nat)              -- 2 : Nat
#eval 2 + 3                   -- 5

def double (n : Nat) : Nat := 2 * n
#eval double 21               -- 42
#check double                 -- double : Nat → Nat

-- Functions are values. `fun x => ...` is Julia's `x -> ...` / Scheme's `lambda`.
def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
#eval twice double 5          -- 20

-- Inductive types: the way new data types are born. This is `Nat`, essentially.
-- A value of the type is built *only* from its constructors. Here that means `zero`, or
-- `succ` ("successor", the next number) applied to a smaller `MyNat`:
--   0 = zero,  1 = succ zero,  2 = succ (succ zero), ...
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

def MyNat.add : MyNat → MyNat → MyNat
  | n, .zero   => n
  | n, .succ m => .succ (MyNat.add n m)      -- recursion = pattern matching, like Scheme + cond

/-! ## 2. Propositions are types; proofs are terms (Curry-Howard)

The *type* `2 + 2 = 4` is a proposition. A *term* of that type is a proof of it.
`rfl : a = a` is the proof that anything equals itself; Lean accepts it for `2 + 2 = 4`
because both sides *compute* to the same value.

Caveat: `rfl` only works when both sides reduce to the same term *by computation alone*.
That is typically true for concrete numbers, and often false once a variable `n` is involved:
`n + 0 = n` is `rfl`, but `0 + n = n` is not (`+` recurses on its second argument, so it
gets stuck on a variable there). Facts that hold for *all* `n` usually need reasoning
(`omega`, `simp`, `induction`, ...), not computation.

Curry-Howard dictionary: proposition = type, proof = term, `P → Q` = function type,
`P ∧ Q` = pair, `P ∨ Q` = tagged union (sum type), `∃ x, P x` = (witness, proof) pair.
-/

-- `#check` prints the type of a term, and does not run anything. `(e : Prop)` is a type
-- ascription: it says `2 + 2 = 4` is a proposition (whether or not it is true).
#check (2 + 2 = 4 : Prop)
theorem two_plus_two : 2 + 2 = 4 := rfl

-- Implication `P → Q` is literally a function type: a proof of it turns proofs of P into proofs of Q.
theorem imp_trans {P Q R : Prop} (hpq : P → Q) (hqr : Q → R) : P → R :=
  fun hp => hqr (hpq hp)

-- "And" is a pair, "Or" is a tagged union, "∃" is a dependent pair.
-- `⟨a, b⟩` (type `\<` and `\>`) is anonymous-constructor notation: it builds a value of any
-- type with a single constructor (`∧`, `∃`, pairs, structures), and also destructures one
-- when used as a pattern.
theorem and_swap {P Q : Prop} : P ∧ Q → Q ∧ P :=
  fun ⟨hp, hq⟩ => ⟨hq, hp⟩

-- `Or` has two constructors: `Or.inl : P → P ∨ Q` ("inject left") and
-- `Or.inr : Q → P ∨ Q` ("inject right"). To use an `∨` you must handle both cases.
theorem or_swap {P Q : Prop} : P ∨ Q → Q ∨ P
  | .inl hp => .inr hp
  | .inr hq => .inl hq

-- `⟨7, rfl⟩` = (witness `7`, proof that `7 * 7 = 49`); `rfl` works since that computes.
theorem exists_example : ∃ n : Nat, n * n = 49 := ⟨7, rfl⟩

/-! ## 3. Same proofs, tactic style

Writing proof terms by hand gets painful. *Tactic mode* (`by ...`) lets you build the term
interactively. Put your cursor after each tactic and read the goal state in the Infoview:
this goal-state-in, tactic-applied, goal-state-out loop is exactly what AI provers
operate on in Phase 2.

Tactics used so far (in the Infoview, `⊢` is the goal; above it are your hypotheses):
- `intro h`      assume the left side of a `→` (or `∀`); `intro ⟨a, b⟩` also splits an `∧`/`∃`.
- `exact e`      close the goal with the term `e`.
- `apply f`      the goal is `R` and `f : Q → R`: replace the goal by `Q`.
- `constructor`  goal is a one-constructor type such as `A ∧ B`: split it into goals for each part.
- `· tac`        (type `\.`) focus on the first remaining goal; use one bullet per goal.
-/

theorem imp_trans' {P Q R : Prop} (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro hp          -- assume P; goal becomes R
  apply hqr         -- to prove R, suffices to prove Q
  apply hpq         -- to prove Q, suffices to prove P
  exact hp          -- we have P

theorem and_swap' {P Q : Prop} : P ∧ Q → Q ∧ P := by
  intro ⟨hp, hq⟩
  constructor       -- split the ∧ goal into two goals
  · exact hq
  · exact hp

/-! ## 4. Exercises

Replace each `sorry` with a proof. `sorry` is Lean's "trust me" placeholder: it compiles
with a warning, which is how we'll later write proof *skeletons* for agents to fill in.

Suggestion: solve each one twice, once in term mode and once with tactics (`by ...`),
and compare. Name the second one with a prime (`ex_curry'`), as in section 3.
Stuck? Read the error and the goal state in the Infoview before guessing.
-/

-- 4.1 (term mode or tactics, your choice)
-- Hint: `∧` binds tighter than `→`, and the nesting in the hypothesis `(P ∧ Q) ∧ R`
-- is mirrored by a nested pattern `⟨⟨hp, hq⟩, hr⟩`. The goal `P ∧ (Q ∧ R)` is another
-- `∧` inside an `∧`: after `constructor`, one of the goals is itself an `∧`.
theorem ex_and_assoc {P Q R : Prop} : (P ∧ Q) ∧ R → P ∧ (Q ∧ R) :=
  fun ⟨⟨hp, hq⟩, hr⟩ => ⟨hp, ⟨hq, hr⟩⟩

theorem ex_and_assoc' {P Q R : Prop} : (P ∧ Q) ∧ R → P ∧ (Q ∧ R) := by
  intro ⟨⟨hp, hq⟩, hr⟩
  constructor
  · exact hp
  · exact ⟨hq, hr⟩

-- 4.2 Currying at the level of proofs.
-- Hint: arrows associate to the right, so the goal is `(P ∧ Q → R) → P → Q → R`:
-- three things to `intro` (the first is a *function*, so give it a plain name like `f`,
-- not an `⟨_, _⟩` pattern), then produce an `R`. In term mode: `fun f hp hq => ...`.
theorem ex_curry {P Q R : Prop} : (P ∧ Q → R) → (P → Q → R) :=
  fun f hp hq => f ⟨hp, hq⟩

theorem ex_curry' {P Q R : Prop} : (P ∧ Q → R) → (P → Q → R) := by
  intro f hp hq
  apply f ⟨hp, hq⟩

-- 4.3 Disjunction elimination.
-- Hint: take `h : P ∨ Q` apart, one case per constructor (`inl`/`inr`).
--   tactics:   `rcases h with p | q`   (then one bullet `·` per case)
--   term mode: `match h with | .inl p => ... | .inr q => ...`
-- Don't reuse the names `hp`/`hq`: they're already taken by the functions in the statement.
theorem ex_or_elim {P Q R : Prop} (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R :=
  match h with
  | .inl p => hp p
  | .inr q => hq q

theorem ex_or_elim' {P Q R : Prop} (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by
  rcases h with p | q
  · apply hp p
  · apply hq q

-- 4.4 Prove `triple n = 3 * n` for all n.
-- Try `rfl` first and read the error: it fails, because `3 * n` is stuck on the variable
-- `n` (`rfl` does work for a concrete number, e.g. `triple 5 = 3 * 5`). This is a fact
-- about *all* `n`, so use reasoning instead:
--   tactics:   `unfold triple` (or `simp [triple]`) exposes `n + n + n`, then `omega`.
--              `omega` decides linear arithmetic over `Nat`/`Int`; it doesn't see
--              inside definitions, hence the `unfold`.
--   term mode (harder, optional): chain equalities with `Eq.symm`, `Eq.trans`, `congrArg`
--              and library lemmas like `Nat.two_mul`, `Nat.succ_mul`; `#check` them.
def triple (n : Nat) : Nat := n + n + n

theorem triple_eq (n : Nat) : triple n = 3 * n :=
  (congrArg (· + n) (Nat.two_mul n).symm).trans (Nat.succ_mul 2 n).symm

theorem triple_eq' (n : Nat) : triple n = 3 * n := by
  unfold triple
  omega

-- 4.5 Another proof that `rfl` can't do: induction.
-- Tactics:
--   induction n with
--   | zero => ...          -- goal for 0; often closed by `rfl`
--   | succ k ih => ...     -- goal for k + 1, with `ih` the hypothesis for `k`
-- In the `succ` case: `simp only [sumTo]` unfolds `sumTo (k + 1)`; then rewrite so the
-- goal contains `2 * sumTo k` exactly as `ih` states it (`rw [Nat.mul_add]` distributes),
-- `rw [ih]` to eliminate `sumTo`, and `ring` to finish the polynomial identity.
-- `omega` will NOT work here: the goal multiplies variables (`n * (n + 1)`), which is
-- nonlinear, and `omega` only handles linear arithmetic.
-- Term mode: a proof by induction is a recursive function. Match on `n` with arms
-- `| 0 => ...` and `| n + 1 => ...`, and the recursive call `sumTo_formula n` is `ih`
-- (`have ih := sumTo_formula n`). Put `by` on the arithmetic of the step if you like.
def sumTo : Nat → Nat
  | 0     => 0
  | n + 1 => sumTo n + (n + 1)

theorem sumTo_formula (n : Nat) : 2 * sumTo n = n * (n + 1) :=
  match n with
  | 0     => rfl
  | n + 1 => by
    have ih := sumTo_formula n
    simp only [sumTo]
    rw [Nat.mul_add, ih]
    ring

theorem sumTo_formula' (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [Nat.mul_add, ih]
    ring
