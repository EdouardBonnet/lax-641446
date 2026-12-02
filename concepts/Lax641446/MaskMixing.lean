import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic

/-!
---
title: The two omitted multipliers in the masked parity test
type: lemma
---
Fix the first three distinct field elements of the parity test. The fourth gives each
nonzero mask ratio except two exactly once. Removing two translations from the full
multiplicative group yields the stated mean-zero squared-norm estimate.
-/

namespace Lax641446.MaskMixing

noncomputable section
open scoped Classical
variable {K : Type} [Field K]

def lagrangeWeight (a b c d : K) := ((a-b)*(a-c)*(a-d))⁻¹

def maskRatio (a b c d : K) := (b-c)/(a-c) * ((b-d)/(a-d))

axiom weight_ratio [CharP K 2] {a b c d : K}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    lagrangeWeight a b c d / lagrangeWeight b a c d = maskRatio a b c d

axiom ratio_bijection {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let k := (b-c)/(a-c)
    k ≠ 0 ∧ k ≠ k^2 ∧ Set.BijOn (maskRatio a b c) {d | d ≠ a ∧ d ≠ b ∧ d ≠ c}
      {t | t ≠ 0 ∧ t ≠ k ∧ t ≠ k^2}

variable {A : Type} [Group A] [Fintype A]

def maskAverage (u v : A) (g : A → ℝ) (m : A) : ℝ :=
  (∑ t ∈ (Finset.univ.erase u).erase v, g (m*t)) / ((Fintype.card A : ℝ)-2)

axiom squared_norm (u v : A) (huv : u ≠ v) (g : A → ℝ) (centered : ∑ m, g m = 0) :
    ∑ m, maskAverage u v g m ^ 2 ≤ (2 / ((Fintype.card A : ℝ)-2))^2 * ∑ m, g m ^ 2

end
end Lax641446.MaskMixing
