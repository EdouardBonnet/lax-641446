import Lax641446.CommonWidthLoss
import Lax641446.PredicateSignal

/-!
---
title: Paying the ordered and amplitude errors of the common width
type: theorem
---
At the selected stage, each ordered coupling costs at most 20 times
the stage error and the centered amplitude deficit costs at most 40
times that error. The estimates include the exterior and amplitude
integrability needed to threshold the common width.
-/
namespace Lax641446.WidthPayments
open MeasureTheory Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.ScoreFunding Lax641446.FormulaComparisons Lax641446.ForcedProjections Lax641446.GradientChain
open Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.SignedLookups Lax641446.CommonWidthLoss
open Lax641446.PrimaryPresentations Lax641446.WidthThreshold Lax641446.SharedLookupKernel
noncomputable section
axiom bounds {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (lowCut : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) :
    let D := tested (Z.tests F).M d hp
    let P := (Z.tests F).sampler
    let η := Measure.pi (raw (h:=Lax641446.FormulaCapture.halves Z.plan.history) P.primary)
    let w := width D P (descriptor d h) h
    let g := response D P h
    let L := amplitudeLoss D P (descriptor d h) h
    (∀ z r, Integrable (fun a => max (|g z r a|-w z r) 0) Lax641446.PrimaryScoreLaw.amplitude) ∧
      Integrable L η ∧ (∫ z, L z ∂η)≤40*Z.calibration.delta*ν ∧
      ∀ o, Integrable (fun z => downward (ordered (Z.tests F).M o) (w z)) η ∧
        (∫ z, downward (ordered (Z.tests F).M o) (w z) ∂η)≤20*Z.calibration.delta*ν
end
end Lax641446.WidthPayments
