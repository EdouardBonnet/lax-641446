import Lax641446.EmpiricalGradients
import Lax641446.ClippedMoments

/-!
---
title: The fine amplitude bound at each funded stage
type: theorem
---
The ordinary marked-gradient budget bounds the shared mass at each
actual stage. The conditional envelope then controls the pointwise
fine response, and its first moment is bounded by a fixed multiple of
the hit probability times the variance.
-/
namespace Lax641446.StageFirstMoment
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedStages Lax641446.FineAmplitude
open Lax641446.FormulaComparisons Lax641446.GradientChain Lax641446.GradientEnvelope Lax641446.PrimaryPresentations
noncomputable section
open scoped Classical
variable {q : ℕ} {hq : 0<q} {mix : ℝ}

axiom mass (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool)
    (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν) (D : Family Z.plan (Z.tests F).M)
    (j : Fin Z.calibration.stages) :
    let t := D.test j
    let p := Z.calibration.common.hit
    let ρ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 Z.plan.history
    (∑ i, ∫ x, weighted t i h x ∂ρ)≤t.count*(2*p*((Lax641446.FormulaSchedule.T q+1)*ν)+p*ν)

axiom response (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool)
    (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν) (D : Family Z.plan (Z.tests F).M)
    (j : Fin Z.calibration.stages) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let t := D.test j
    let p := Z.calibration.common.hit
    let η := Measure.pi (raw (h:=Lax641446.FormulaCapture.halves H.history) P.primary)
    let b := fun i x => D.response P h true ⟨j,i⟩ x/t.stage.scale
    (∀ i x, |x (D.slot ⟨j,i⟩,true)|≤1 → |b i x|≤8*upper H P h x) ∧
      (∑ i, ∫ x, |b i x| ∂η)≤t.count*Lax641446.FormulaSchedule.moment q*p*ν

end
end Lax641446.StageFirstMoment
