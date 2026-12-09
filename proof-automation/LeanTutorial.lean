module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LLMlean

namespace CoverThomas

open scoped BigOperators

@[expose] public noncomputable section

/-- Joint probability mass function of X and Y on finite alphabets. -/
structure JointLaw (α β : Type*) [Fintype α] [Fintype β] where
  mass : α → β → ℝ
  nonneg : ∀ x y, 0 ≤ mass x y
  total : (∑ x, ∑ y, mass x y) = 1

variable {α β : Type*} [Fintype α] [Fintype β]

def marginalX (p : JointLaw α β) (x : α) : ℝ := ∑ y, p.mass x y

def marginalY (p : JointLaw α β) (y : β) : ℝ := ∑ x, p.mass x y

def mutualInfo (p : JointLaw α β) : ℝ :=
  ∑ x, ∑ y, p.mass x y * Real.logb 2 (p.mass x y / (marginalX p x * marginalY p y))

def entropyX (p : JointLaw α β) : ℝ :=
  -(∑ x, marginalX p x * Real.logb 2 (marginalX p x))

def condEntropyXGivenY (p : JointLaw α β) : ℝ :=
  -(∑ x, ∑ y, p.mass x y * Real.logb 2 (p.mass x y / marginalY p y))

/-- Cover and Thomas, §2.4, equation (2.39). -/
theorem mutualInfo_eq_entropyX_sub_condEntropyXGivenY (p : JointLaw α β) :
    mutualInfo p = entropyX p - condEntropyXGivenY p := by
  -- llmqed
  sorry

end

end CoverThomas
