module
import LLMlean

public section

namespace FactorialDemo

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

local notation:100 n "!" => factorial n

theorem dvd_factorial :
    ∀ n : Nat, ∀ k ≤ n, 0 < k → k ∣ n ! := by
  intro n
  induction n <;>
    grind [Nat.dvd_mul_right,
           Nat.dvd_mul_left_of_dvd,
           factorial]

theorem dvd_factorial' : ∀ n : Nat, ∀ k ≤ n, 0 < k → k ∣ n ! := by
  intro n
  induction n with
  | zero =>
    intro k hk hpos
    omega
  | succ n ih =>
    intro k hk hpos
    change k ∣ (n + 1) * factorial n
    by_cases h : k = n + 1
    · subst k
      exact Nat.dvd_mul_right _ _
    · have hk' : k ≤ n := by omega
      exact Nat.dvd_mul_left_of_dvd (ih k hk' hpos) _

end FactorialDemo
