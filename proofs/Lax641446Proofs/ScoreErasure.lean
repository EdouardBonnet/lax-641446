import Lax641446.ScoreErasure
import Lax641446Proofs.PrimaryScoreLaw

namespace Lax641446Proofs.ScoreErasure
open MeasureTheory ProbabilityTheory Set Filter Lax641446.ScoreErasure
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrimaryScoreLaw Lax641446Proofs.PrefixLaws
noncomputable section

private instance : IsProbabilityMeasure live := by
  constructor
  simp only [live, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem split_amplitude (g : ℝ → ℝ) (mg : Measurable g) (C : ℝ) (bg : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂amplitude) = (1/2)*g 0+(1/2)*(∫ x, g x ∂live) := by
  rw [Lax641446Proofs.PrimaryScoreLaw.amplitude_average g mg C bg, live, integral_smul_measure,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

/--
---
conclusion: Lax641446.ScoreErasure.contraction
---
Split the first and second moments at the erasure atom. The squared
conditional mean on the live part is bounded by its second moment.
After averaging, the remaining difference includes the nonnegative
square of the gap between the erased value and the live mean.
-/
theorem contraction {α : Type} [Fintype α] (P : Law α) (f : α → ℝ → ℝ)
    (mf : ∀ r, Measurable (f r)) (C c : ℝ) (bound : ∀ r a, |f r a| ≤ C)
    (erased : ∀ r, f r 0 = c) : 2*visibleEnergy P f ≤ energy P f := by
  let m (r : α) := ∫ a, f r a ∂live
  let E (r : α) := ∫ a, (f r a)^2 ∂live
  have h1 (r : α) : visible f r = (1/2)*c + (1/2)*m r := by
    rw [visible,split_amplitude _ (mf r) C (bound r),erased]
  have h2 (r : α) : (∫ a, (f r a)^2 ∂amplitude) = (1/2)*c^2 + (1/2)*E r := by
    rw [split_amplitude _ ((mf r).pow_const 2) (C^2) (fun a => ?_),erased]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound r a) _
  have h3 (r : α) : (visible f r)^2 = (1/4)*c^2+(c/2)*m r+(1/4)*(m r)^2 := by
    rw [h1]
    ring
  have jensen (r : α) : (m r)^2 ≤ E r := by
    have lp : MemLp (f r) 2 live :=
      .of_bound (mf r).aestronglyMeasurable C (Eventually.of_forall (bound r))
    have h := variance_nonneg (f r) live
    rw [variance_eq_sub lp] at h
    exact sub_nonneg.mp h
  have comp := mean_mono P jensen
  simp only [visibleEnergy,energy,h3,h2,mean_add,mean_const,mean_scale]
  rw [funext h1]
  simp only [mean_add,mean_const,mean_scale]
  nlinarith only [comp,sq_nonneg (c-mean P m)]

end
end Lax641446Proofs.ScoreErasure
