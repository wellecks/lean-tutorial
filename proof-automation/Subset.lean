module
import Mathlib.Data.Set.Defs

theorem foo (R S T : Set ℕ) (hRS : R ⊆ S) (hST : S ⊆ T) : R ⊆ T := by
  intro x hx
  exact hST (hRS hx)
