module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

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
  have splitTerm (x : α) (y : β) :
      p.mass x y * Real.logb 2 (p.mass x y / (marginalX p x * marginalY p y)) =
        p.mass x y * Real.logb 2 (p.mass x y / marginalY p y) -
        p.mass x y * Real.logb 2 (marginalX p x) := by
    by_cases hxy : p.mass x y = 0
    · simp [hxy]
    have hpos := lt_of_le_of_ne (p.nonneg x y) (Ne.symm hxy)
    have hx : 0 < marginalX p x :=
      hpos.trans_le (Finset.single_le_sum (fun j _ => p.nonneg x j) (Finset.mem_univ y))
    have hy : 0 < marginalY p y :=
      hpos.trans_le (Finset.single_le_sum (fun i _ => p.nonneg i y) (Finset.mem_univ x))
    rw [div_mul_eq_div_div_swap, Real.logb_div (div_ne_zero hxy hy.ne') hx.ne', mul_sub]
  simp only [mutualInfo, entropyX, condEntropyXGivenY, splitTerm, Finset.sum_sub_distrib,
    ← Finset.sum_mul, neg_sub_neg]
  rfl

end

end CoverThomas
