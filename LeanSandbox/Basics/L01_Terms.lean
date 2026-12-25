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

-- Inductive types: the way new data types are born. This is `Nat`, essentially:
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
-/

#check (2 + 2 = 4 : Prop)
theorem two_plus_two : 2 + 2 = 4 := rfl

-- Implication `P → Q` is literally a function type: a proof of it turns proofs of P into proofs of Q.
theorem imp_trans {P Q R : Prop} (hpq : P → Q) (hqr : Q → R) : P → R :=
  fun hp => hqr (hpq hp)

-- "And" is a pair, "Or" is a tagged union, "∃" is a dependent pair.
theorem and_swap {P Q : Prop} : P ∧ Q → Q ∧ P :=
  fun ⟨hp, hq⟩ => ⟨hq, hp⟩

theorem or_swap {P Q : Prop} : P ∨ Q → Q ∨ P
  | .inl hp => .inr hp
  | .inr hq => .inl hq

theorem exists_example : ∃ n : Nat, n * n = 49 := ⟨7, rfl⟩

/-! ## 3. Same proofs, tactic style

Writing proof terms by hand gets painful. *Tactic mode* (`by ...`) lets you build the term
interactively. Put your cursor after each tactic and read the goal state in the Infoview:
this goal-state-in, tactic-applied, goal-state-out loop is exactly what AI provers
operate on in Phase 2.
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
-/

-- 4.1 (term mode or tactics, your choice)
theorem ex_and_assoc {P Q R : Prop} : (P ∧ Q) ∧ R → P ∧ (Q ∧ R) :=
  fun ⟨⟨hp, hq⟩, hr⟩ => ⟨hp, ⟨hq, hr⟩⟩

theorem ex_and_assoc' {P Q R : Prop} : (P ∧ Q) ∧ R → P ∧ (Q ∧ R) := by
  intro ⟨⟨hp, hq⟩, hr⟩
  constructor
  · exact hp
  · exact ⟨hq, hr⟩

-- 4.2 Function composition at the level of proofs.
theorem ex_curry {P Q R : Prop} : (P ∧ Q → R) → (P → Q → R) :=
  fun f hp hq => f ⟨hp, hq⟩

theorem ex_curry' {P Q R : Prop} : (P ∧ Q → R) → (P → Q → R) := by
  intro f hp hq
  apply f ⟨hp, hq⟩

-- 4.3 Disjunction elimination. Hint: `rcases h with hp | hq`, or `cases h`.
theorem ex_or_elim {P Q R : Prop} (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R :=
  match h with
  | .inl p => hp p
  | .inr q => hq q

theorem ex_or_elim' {P Q R : Prop} (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by
  rcases h with p | q
  · apply hp p
  · apply hq q

-- 4.4 Define `triple` and prove it equals `3 * n` for all n. Try `rfl`, then `omega`.
def triple (n : Nat) : Nat := n + n + n

theorem triple_eq (n : Nat) : triple n = 3 * n :=
  (congrArg (· + n) (Nat.two_mul n).symm).trans (Nat.succ_mul 2 n).symm

theorem triple_eq' (n : Nat) : triple n = 3 * n := by
  unfold triple
  omega

-- 4.5 Write a proof you can't do with `rfl`: induction. The goal after `induction n` has two cases.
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
