/-
# Quiz 1: Phase 1 review (Lessons 1-3)

No hints. Replace each `sorry` with a proof. Any tactic or term is fair game, including
`exact?`, `apply?`, `simp?`, `omega`, `ring`, `nlinarith`, `tauto`, and so on.

Suggested rules for yourself:
- First pass with no looking back at the lessons; second pass with the lessons open.
- Note which problems you needed `exact?` for, and which tactic you reached for first on each.
- Time-box: if you've been stuck on one for 15 minutes, leave it `sorry` and move on.

Problems are roughly ordered by lesson, and by difficulty within each group.
-/

import Mathlib

/-! ### Logic -/

theorem q1 {P Q : Prop} : (P → Q) → (¬ Q → ¬ P) := by
  sorry

theorem q2 {P Q : Prop} (h : P ∨ Q) (hnp : ¬ P) : Q := by
  sorry

theorem q3 {α : Type} {P Q : α → Prop} : (∃ x, P x) ∧ (∀ x, P x → Q x) → ∃ x, Q x := by
  sorry

/-! ### Induction -/

def sumDouble : Nat → Nat
  | 0     => 0
  | n + 1 => sumDouble n + 2 * (n + 1)

theorem q4 (n : Nat) : sumDouble n = n * (n + 1) := by
  sorry

def dbl : List Nat → List Nat
  | []      => []
  | x :: xs => (2 * x) :: dbl xs

theorem q5 (xs : List Nat) : (dbl xs).length = xs.length := by
  sorry

theorem q6 (xs ys : List Nat) : dbl (xs ++ ys) = dbl xs ++ dbl ys := by
  sorry

/-! ### Inequalities -/

theorem q7 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  sorry

/-! ### Sets and functions -/

theorem q8 (A B C : Set ℕ) (h : A ⊆ B) : A ∩ C ⊆ B ∩ C := by
  sorry

theorem q9 {f g : ℕ → ℕ} (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  sorry

/-! ### Quantifiers -/

theorem q10 : ¬ ∀ n : ℕ, ∃ m, m * m = n := by
  sorry

/-! ### Finding lemmas -/

theorem q11 (n : ℕ) : Even (n * (n + 1)) := by
  sorry
