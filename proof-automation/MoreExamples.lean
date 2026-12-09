module
import LLMlean

public section

namespace MoreExamples

example (f : Nat → Nat) (a b : Nat) (h : a = b + 1) : f (a + 1) = f (b + 2) := by
  grind

theorem casesOr {P Q R : Prop} (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by
  cases h with
  | inl p => exact hp p
  | inr q => exact hq q

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

end MoreExamples
