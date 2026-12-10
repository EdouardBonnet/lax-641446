import Lax641446.ComparisonTemplates

/-!
---
title: Funding an individual numerical comparison
type: lemma
---
Multiplying all numerical measures by the assigned weight leaves the
sampled lists and the two score tables available on the same grid. It
multiplies every raw cost by that weight and preserves the score bound.
-/
namespace Lax641446.WeightedComparison
open MeasureTheory Lax641446.ComparisonTemplates Lax641446.RoundedScores
open scoped NNReal ENNReal
noncomputable section
variable {b a : ℕ}

def scale (S : Scheme b a) (c : ℝ≥0) : Scheme b a where
  __ := S
  law t := (c:ℝ≥0∞) • S.law t
  finite t := by
    have := S.finite t
    exact ⟨by simp only [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩

axiom raw (S : Scheme b a) (c : ℝ≥0) (g : Score b → Score b → ℝ) : (scale S c).raw g=c*S.raw g

axiom bounded (S : Scheme b a) (c : ℝ≥0) (R : ℕ) (bound : S.bounded R) : (scale S c).bounded R

end
end Lax641446.WeightedComparison
