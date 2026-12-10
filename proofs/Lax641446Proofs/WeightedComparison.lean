import Lax641446.WeightedComparison
import Lax641446Proofs.ComparisonTemplates

namespace Lax641446Proofs.WeightedComparison
open MeasureTheory Lax641446.ComparisonTemplates Lax641446.RoundedScores Lax641446.WeightedComparison
open scoped NNReal ENNReal
noncomputable section
variable {b a : ℕ}

/--
---
conclusion: Lax641446.WeightedComparison.raw
---
Bochner integration scales with each finite measure. Pull the common
factor outside the sum over the original rational seeds.
-/
theorem raw (S : Scheme b a) (c : ℝ≥0) (g : Score b → Score b → ℝ) : (scale S c).raw g=c*S.raw g := by
  unfold Scheme.raw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (S.weight i:ℝ)*(∫ v, g (S.score false i v) (S.score true i v) ∂(c:ℝ≥0∞) • S.law (S.pattern i))=_
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]; ring

/--
---
conclusion: Lax641446.WeightedComparison.bounded
---
The score bounds hold almost everywhere after scaling each measure.
Both endpoints use the original local table.
-/
theorem bounded (S : Scheme b a) (c : ℝ≥0) (R : ℕ) (bound : S.bounded R) : (scale S c).bounded R :=
  fun i => Measure.ae_smul_measure (bound i) (c:ℝ≥0∞)
end
end Lax641446Proofs.WeightedComparison
