/-
# Lesson 2: Rewriting, case analysis, and induction

Lesson 1 introduced terms and the basic tactics (`intro`, `exact`, `apply`, `constructor`).
This lesson adds the three workhorses of everyday proving:

1. **Rewriting** an equation into the goal (`rw`, `simp`, `calc`).
2. **Case analysis** on `∨`, `∃`, and decidable facts (`rcases`, `obtain`, `by_cases`).
3. **Induction**, on numbers and on lists, with the same loop as Lesson 1:
   goal in, tactic applied, goal out.

Run with `lake env lean LeanSandbox/Basics/L02_Rewriting_Induction.lean`.
Remember to read the goal state in the Infoview after every tactic.
-/

import Mathlib

/-! ## 1. Rewriting -/

-- `rw [h]` with `h : a = b` replaces `a` by `b` in the goal. It looks for the *left side
-- of `h`, written exactly*, so the goal may need rearranging first (see `calc` below).
-- After rewriting, `rw` tries `rfl` automatically, which is why the proof below finishes.
theorem rw_example (a b c : Nat) (h : a = b) (h2 : b = c) : a = c := by
  rw [h, h2]               -- goal: a = c  →  b = c  →  c = c  (closed by rfl)

-- Library lemmas are equations too: `Nat.add_comm : a + b = b + a`.
theorem rw_lemma (a b : Nat) : a + b = b + a := by
  rw [Nat.add_comm]

-- `rw [h] at h'` rewrites inside a hypothesis; `rw [← h]` rewrites right to left.
theorem rw_at (a b : Nat) (h : a + 0 = b) : a = b := by
  rw [Nat.add_zero] at h
  exact h

-- `simp` rewrites with a big database of lemmas until nothing changes. `simp [foo]`
-- adds `foo` (a definition or a lemma) to the database. It's the tool for "obvious" goals,
-- but it's opaque: if it fails, switch to `rw` or `simp only [...]` to see what's going on.
theorem simp_example (xs : List Nat) : (xs ++ []).length = xs.length := by
  simp

-- `calc` writes a chain of equalities, one justified step per line. In term position (no
-- `by` before it), each `_` stands for the right-hand side of the previous line.
theorem calc_example (a b : Nat) (h : a = b) : a + a = 2 * b :=
  calc a + a = b + b := by rw [h]
    _ = 2 * b := by omega

/-! ## 2. Case analysis -/

-- To *use* an `∨` you must handle both cases; to *prove* one, choose a side with
-- `left` / `right`.
theorem or_comm_example {P Q : Prop} (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq    -- one goal per constructor: `inl` then `inr`
  · right
    exact hp
  · left
    exact hq

-- `rcases` patterns nest: `⟨a, b⟩` for `∧`/`∃`, `a | b` for `∨`. `intro` accepts the same
-- patterns, and `obtain ⟨x, hx⟩ := h` is `rcases` in `have`-style.
theorem not_forall_not_of_exists {p : Nat → Prop} : (∃ x, p x) → ¬ (∀ x, ¬ p x) := by
  intro ⟨x, hx⟩ hall      -- `¬ A` unfolds to `A → False`, so `intro` works on it
  exact hall x hx

-- `by_cases h : P` splits into a goal where `h : P` and one where `h : ¬ P`.
theorem by_cases_example (n : Nat) : n = 0 ∨ n > 0 := by
  by_cases h : n = 0
  · left
    exact h
  · right
    omega

/-! ## 3. Induction

To prove `∀ n, P n`, prove `P 0` and prove `P k → P (k + 1)`. The recursive definition
tells you how to unfold each case: use `simp only [f]` (or `unfold f`) on the `k + 1` goal.
Strategy for the step: unfold, rewrite with `ih` to eliminate the recursive call, then
finish the algebra (`omega` if it's linear, `ring` if variables multiply each other).
-/

-- Sum of the first n odd numbers is n². The step is nonlinear, so `ring`, not `omega`.
def sumOdd : Nat → Nat
  | 0     => 0
  | n + 1 => sumOdd n + (2 * n + 1)

theorem sumOdd_eq (n : Nat) : sumOdd n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumOdd]     -- goal: sumOdd k + (2 * k + 1) = (k + 1) * (k + 1)
    rw [ih]                -- goal: k * k + (2 * k + 1) = (k + 1) * (k + 1)
    ring

-- The same idea works on lists. A list is `[]` or `x :: xs`, just like `zero` / `succ`;
-- `induction xs with | nil => ... | cons x xs ih => ...`.
def len {α : Type} : List α → Nat
  | []      => 0
  | _ :: xs => len xs + 1

theorem len_append {α : Type} (xs ys : List α) : len (xs ++ ys) = len xs + len ys := by
  induction xs with
  | nil => simp [len]
  | cons x xs ih =>
    simp only [List.cons_append, len]   -- `(x :: xs) ++ ys` is `x :: (xs ++ ys)`
    omega                               -- linear, and `ih` is in context

/-! ## 4. Exercises

Replace each `sorry`. As in Lesson 1, these are *proof skeletons*.
Tip: when stuck, put `trace_state` or just your cursor right before the problem line and
compare the goal to the left-hand side of the lemma you're trying to `rw` with.
-/

-- 4.1 Distribute `∧` over `∨`.
-- Hint: `intro ⟨hp, hqr⟩`, then `rcases hqr with hq | hr`. To build an `∨` goal, either
-- use `left`/`right` or write the term `Or.inl ⟨_, _⟩` / `Or.inr ⟨_, _⟩`.
theorem and_or_distrib {P Q R : Prop} : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro ⟨hp, hqr⟩
  rcases hqr with hq | hr
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hr⟩

-- 4.2 Use an existential, then build a new one.
-- Hint: `obtain ⟨x, hp, hq⟩ := h` splits the witness and both conjuncts; then give the
-- same witness back with `exact ⟨x, _⟩`.
theorem exists_of_and {p q : Nat → Prop} (h : ∃ x, p x ∧ q x) : ∃ x, q x := by
  obtain ⟨x, hp, hq⟩ := h
  exact ⟨x, hq⟩

-- 4.3 A calc chain.
-- Hint: `calc a = b + 1 := h1`, then `_ = (c + 1) + 1 := by rw [h2]`, then finish with
-- `omega`. Each line must be a true equation; the first `a` and last `c + 2` are fixed
-- by the theorem statement.
theorem calc_exercise (a b c : Nat) (h1 : a = b + 1) (h2 : b = c + 1) : a = c + 2 := by
  calc a = b + 1 := h1
    _ = (c + 1) + 1 := by rw [h2]
    _ = c + 2 := by omega

-- 4.4 Induction on numbers.
def pow2 : Nat → Nat
  | 0     => 1
  | n + 1 => 2 * pow2 n

-- Hint: in the `succ` case the goal is `0 < 2 * pow2 k` and `ih : 0 < pow2 k`: linear, so
-- `omega` after `simp only [pow2]`. (The `zero` case is closed by `decide` or `simp [pow2]`.)
theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => simp [pow2]
  | succ k ih =>
    simp only [pow2]
    omega

-- Hint: `2 ^ (k + 1)` is rewritten by `Nat.pow_succ : a ^ (b + 1) = a ^ b * a`.
-- After `rw [ih, Nat.pow_succ]` the goal is linear again, so `omega` finishes.
theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow2]
    rw [ih, Nat.pow_succ]
    omega

-- 4.5 Induction on lists: reverse. Use `len` and `len_append` from above.
def rev {α : Type} : List α → List α
  | []      => []
  | x :: xs => rev xs ++ [x]

-- Hint: `simp only [rev, len, len_append]` then `omega`; `len [x]` unfolds to `0 + 1`.
theorem rev_len {α : Type} (xs : List α) : len (rev xs) = len xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rev, len, len_append]
    rw [ih]

-- Hint: `nil` case: `simp [rev]`. `cons` case: `simp [rev, ih, List.append_assoc]`.
-- (`simp` knows `[] ++ ys = ys` and `xs ++ [] = xs`; you supply associativity.)
theorem rev_append {α : Type} (xs ys : List α) : rev (xs ++ ys) = rev ys ++ rev xs := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih =>
    simp [rev, ih]

-- Hint: you will need `rev_append` as a rewrite rule in the `cons` case:
-- `simp [rev, rev_append, ih]`.
theorem rev_rev {α : Type} (xs : List α) : rev (rev xs) = xs := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih =>
    simp [rev, rev_append, ih]
