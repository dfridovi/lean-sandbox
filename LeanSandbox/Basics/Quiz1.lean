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
  intro h
  contrapose
  exact h

theorem q2 {P Q : Prop} (h : P ∨ Q) (hnp : ¬ P) : Q := by
  exact Or.resolve_right (Or.symm h) hnp

theorem q3 {α : Type} {P Q : α → Prop} : (∃ x, P x) ∧ (∀ x, P x → Q x) → ∃ x, Q x := by
  intro ⟨⟨x, hp⟩, hpq⟩
  exact Exists.intro x (hpq x hp)


/-! ### Induction -/

def sumDouble : Nat → Nat
  | 0     => 0
  | n + 1 => sumDouble n + 2 * (n + 1)

theorem q4 (n : Nat) : sumDouble n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumDouble]
    rw [ih]
    ring

def dbl : List Nat → List Nat
  | []      => []
  | x :: xs => (2 * x) :: dbl xs

theorem q5 (xs : List Nat) : (dbl xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Nat.succ_inj.mpr ih

theorem q6 (xs ys : List Nat) : dbl (xs ++ ys) = dbl xs ++ dbl ys := by
  induction xs with
  | nil => simp only [List.nil_append,dbl]
  | cons x xs ih =>
    simp only [List.cons_append]
    exact List.eq_of_head?_eq_of_tail_eq rfl ih


/-! ### Inequalities -/

theorem q7 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  exact add_sq_le

/-! ### Sets and functions -/

theorem q8 (A B C : Set ℕ) (h : A ⊆ B) : A ∩ C ⊆ B ∩ C := by
  intro x ⟨ha, hc⟩
  simp only [Set.mem_inter_iff]
  exact ⟨h ha, hc⟩

theorem q9 {f g : ℕ → ℕ} (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  exact h (congrArg g hab)


/-! ### Quantifiers -/

theorem q10 : ¬ ∀ n : ℕ, ∃ m, m * m = n := by
  intro h
  specialize h 3
  obtain ⟨m, hm⟩ := h
  have h12 : (m ≤ 1 ∨ m ≥ 2) := by omega
  rcases h12 with h1 | h2
  · interval_cases m <;> simp at hm
  · nlinarith

/-! ### Finding lemmas -/

theorem q11 (n : ℕ) : Even (n * (n + 1)) := by
  have h : (Even n ∨ Even (n + 1)) := by
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl he
    · exact Or.inr ho.add_one
  rcases h with hn | hn1
  · exact hn.mul_right (n + 1)
  · exact hn1.mul_left n
