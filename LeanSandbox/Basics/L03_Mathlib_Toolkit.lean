/-
# Lesson 3: The Mathlib toolkit

So far we proved things about `Nat` and our own definitions, using core Lean tactics.
Mathlib adds (a) many more number systems and automation for them, (b) a huge library of
lemmas, with tools to *search* it, and (c) sets, functions, and quantifier tactics.
This lesson tours the tools you'll use constantly, and that AI provers lean on heavily.

Run with `lake env lean LeanSandbox/Basics/L03_Mathlib_Toolkit.lean`.
-/

import Mathlib

/-! ## 1. Number-crunching tactics

Mathlib has `ℕ` (`\N`), `ℤ` (`\Z`), `ℚ` (`\Q`) and `ℝ` (`\R`). Which tactic to reach for:

| Tactic       | Proves                                                    | Notes |
|--------------|-----------------------------------------------------------|-------|
| `ring`       | equalities that follow from commutative-ring algebra     | ignores hypotheses |
| `norm_num`   | numeric facts: `2/3 + 1/6 = 5/6`, `2^10 = 1024`, `7 ∣ 21` | evaluates literals |
| `linarith`   | goals that are *linear* consequences of hypotheses         | uses hypotheses; `=`, `≤`, `<` |
| `nlinarith`  | like `linarith`, but also tries products of hypotheses     | give hints: `nlinarith [sq_nonneg (a - b)]` |
| `positivity` | goals of the form `0 < e`, `0 ≤ e`, `e ≠ 0`               | syntactic: `x^2 + 1`, sums/products of such |
| `omega`      | linear arithmetic over `ℕ`/`ℤ`                            | not `ℝ`/`ℚ` |
-/

theorem ring_example (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

theorem norm_num_example : (2 : ℚ) / 3 + 1 / 6 = 5 / 6 := by
  norm_num

-- `linarith` combines the hypotheses linearly: here `x ≤ y` and `y < 3` give `x < 3`.
theorem linarith_example (x y : ℝ) (h1 : x ≤ y) (h2 : y < 3) : x < 3 := by
  linarith

-- Squares are nonnegative, but that's nonlinear; supply the key fact as a hint term.
-- `sq_nonneg a : 0 ≤ a ^ 2`. The goal here is exactly that fact for `x - 1`, expanded.
theorem nlinarith_example (x : ℝ) : 0 ≤ x ^ 2 - 2 * x + 1 := by
  nlinarith [sq_nonneg (x - 1)]

theorem positivity_example (x : ℝ) : 0 < x ^ 2 + 1 := by
  positivity

/-! ## 2. Finding lemmas

Mathlib has hundreds of thousands of lemmas; nobody remembers them. Ways to find one:

- `exact?`  closes the goal with a single lemma, and prints which one (`Try this: exact ...`).
- `apply?`  like `exact?` but also suggests lemmas that leave subgoals.
- `rw?`     suggests rewrites that apply to the current goal.
- `simp?`   after a successful `simp`, prints the equivalent `simp only [...]` call.
- `#check Nat.add_comm`   shows a lemma's statement; `#print` shows a definition.
- Naming: lemma names read like the statement: `Nat.add_comm`, `mul_pos`, `sq_nonneg`,
  `Set.mem_inter_iff`. Names without a type prefix (`mul_comm`, `add_assoc`) are general:
  they work in any ring/group/etc., not just one number type. Try `exact?` first.

Try: put `example (n : ℕ) (h : 0 < n) : n ≠ 0 := by exact?` in a scratch file. In the
workflow of Phase 2, the LLM's job is largely to propose the lemma that `exact?` can't find.
-/

/-! ## 3. Sets and functions

`Set α` is the type of sets of elements of `α`. `x ∈ A`, `A ⊆ B`, `A ∩ B`, `A ∪ B`.
Two sets are equal when they have the same elements: `ext x` reduces `A = B` to
`x ∈ A ↔ x ∈ B`. `↔` is proved by `constructor` (one goal per direction).
`A ⊆ B` unfolds to `∀ x, x ∈ A → x ∈ B`, so `intro x hx` works.
-/

theorem inter_comm_example (A B : Set ℕ) : A ∩ B = B ∩ A := by
  ext x
  constructor
  · intro ⟨hA, hB⟩        -- `x ∈ A ∩ B` is `x ∈ A ∧ x ∈ B`
    exact ⟨hB, hA⟩
  · intro ⟨hB, hA⟩
    exact ⟨hA, hB⟩

theorem subset_example (A B C : Set ℕ) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by
  intro x hx
  exact h2 (h1 hx)         -- `h1 hx : x ∈ B`, then `h2 (...) : x ∈ C`

-- `Function.Injective f` unfolds to `∀ a b, f a = f b → a = b`.
-- Working backwards with `apply` peels off one function at a time.
theorem inj_comp_example {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro a b h              -- h : (g ∘ f) a = (g ∘ f) b, i.e. g (f a) = g (f b)
  apply hf                 -- goal becomes f a = f b
  apply hg                 -- goal becomes g (f a) = g (f b)
  exact h                  -- `h` has this type (`∘` unfolds by definition)

/-! ## 4. Quantifier tactics

- `use w`          prove `∃ x, P x` by giving the witness (then proves `P w`, trying `rfl`).
- `rintro ⟨x, hx⟩` is `intro` with a pattern, for goals like `(∃ x, P x) → Q` or `¬ ∃ x, ...`.
- `push Not at h`  pushes a negation inward: `¬ ∀ x, P x` becomes `∃ x, ¬ P x`, and so on.
  (Older Mathlib calls this `push_neg`; it's deprecated.)
- `by_contra h`    assume the negation of the goal as `h`, and prove `False`.
- `specialize h a`, or `have := h a`   instantiate a `∀` hypothesis at a particular value.
-/

theorem use_example : ∃ n : ℕ, n * n = 49 := by
  use 7

theorem push_example (f : ℕ → ℕ) (h : ¬ ∀ x, f x = 0) : ∃ x, f x ≠ 0 := by
  push Not at h
  exact h

theorem by_contra_example (n : ℕ) (h : n * n = 0) : n = 0 := by
  by_contra hn                              -- hn : ¬ n = 0; goal: False
  have h1 : 0 < n := Nat.pos_of_ne_zero hn
  have h2 : 0 < n * n := Nat.mul_pos h1 h1
  omega                                     -- h : n * n = 0 contradicts h2

/-! ## 5. Exercises

Replace each `sorry`. Before writing a proof by hand, ask: which row of the table in
section 1 fits? Then try `exact?` and `apply?` for lemma names.
-/

-- 5.1 Hint: this is linear in `x` and `y`.
theorem ex_linarith (x y : ℝ) (h1 : x + y = 10) (h2 : x - y = 2) : x = 6 := by
  linarith

-- 5.2 A squared form of AM-GM: `2ab ≤ a² + b²`, true for *all* reals (AM-GM itself needs
-- nonnegative inputs and square roots; this is AM-GM applied to `a²` and `b²`, minus the
-- absolute value). Hint: it is equivalent to `0 ≤ (a - b)^2 / 2`, so
-- `nlinarith [sq_nonneg (a - b)]`.
theorem ex_nlinarith (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

-- 5.3 Two different tools, one per theorem.
-- (a) Pure numeric evaluation. Hint: `norm_num`. (`ring` and `nlinarith` also work; `simp`
-- and `rfl` don't.) The exponent `10` is a `ℕ` regardless of the base's type, so no extra
-- type annotations are needed.
theorem ex_norm_num : (2 : ℝ) ^ 10 = 1024 := by
  nlinarith

-- (b) Hint: `positivity` proves goals of the form `0 < e`, `0 ≤ e` or `e ≠ 0` when `e` is
-- built from squares, sums, products and quotients of things it knows are positive.
theorem ex_positivity (x y : ℝ) : 0 < (x ^ 2 + 1) / (y ^ 2 + 1) := by
  positivity

-- 5.4 Set identity (distributivity). Hint: `ext x`, then
-- `simp only [Set.mem_inter_iff, Set.mem_union]` rewrites memberships to `∧`/`∨`,
-- leaving a pure propositional goal that `tauto` closes.
theorem ex_set_distrib (A B C : Set ℕ) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

-- 5.5 Surjectivity of a composition. `Function.Surjective f` is `∀ b, ∃ a, f a = b`.
-- Hint: `intro z`, then use `hg z` to get a `y` (`obtain ⟨y, hy⟩ := hg z`), then `hf y`
-- to get an `x`, then `use x` and finish with `simp [hx, hy]`.
theorem ex_surj_comp {f g : ℕ → ℕ} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hyz⟩ := hg z
  obtain ⟨x, hxyz⟩ := hf y
  use x
  simp [hxyz, hyz]

-- 5.6 Injectivity of an explicit function. Hint: after `intro a b h`, the hypothesis `h`
-- is `(fun x => 2 * x + 1) a = (fun x => 2 * x + 1) b`; `simp only at h` beta-reduces it
-- (plain `simp` might rewrite too much), after which `omega` finishes.
theorem ex_injective : Function.Injective (fun x : ℤ => 2 * x + 1) := by
  intro a b h
  simp only at h
  omega

-- 5.7 There is no largest natural number. Hint: `rintro ⟨x, hx⟩`, then specialize `hx` to
-- `x + 1` with `have := hx (x + 1)`, and finish with `omega`.
theorem ex_no_max : ¬ ∃ x : ℕ, ∀ y, y ≤ x := by
  rintro ⟨x, hx⟩
  specialize hx (x + 1)
  omega
