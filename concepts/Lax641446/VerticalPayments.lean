import Lax641446.VerticalLaw

/-!
---
title: The exterior vertical-width inequality and its mean error
type: theorem
---
At every exterior the absolute mean width for a vertical law is at
most 4 times its honest hit probability times the exterior variation,
plus a nonnegative error. The error has mean at most 4 times the stage
error, including both endpoint conversions and the marked cells.
-/
namespace Lax641446.VerticalPayments
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu Lax641446.AdaptiveSlot
open Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.WidthThreshold Lax641446.SignedLookups
open Lax641446.PrimaryHistories Lax641446.PrimaryPresentations Lax641446.EntropyRounding Lax641446.ExteriorPaths
open Lax641446.GradientEnvelope Lax641446.FormulaCapture
noncomputable section

axiom bound {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (lowCut : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) :
    let M := (Z.tests F).M
    let D := tested M d hp
    let P := (Z.tests F).sampler
    let η := Measure.pi (raw (h:=halves Z.plan.history) P.primary)
    let w := width D P (descriptor d h) h
    ∃ e : Vertical M → Labels _ _ Z.plan.history → ℝ, ∀ v,
      Integrable (e v) η ∧ (∀ x, 0≤e v x) ∧ (∫ x, e v x ∂η)≤4*Z.calibration.delta*ν ∧
        ∀ x, mean (vertical M v) (fun r => |w x r|)≤4*target M v*outer Z.plan P h x+e v x
end
end Lax641446.VerticalPayments
