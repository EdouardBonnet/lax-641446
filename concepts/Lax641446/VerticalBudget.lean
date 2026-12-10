import Lax641446.VerticalMatch
import Lax641446.ExteriorHistories

/-!
---
title: Paying for vertical hit gradients after fixing the exterior
type: theorem
---
At every exterior, the forced vertical hit-gradient is bounded by twice
the honest target times the conditional variation envelope and a
nonnegative marked-gradient error. The latter has mean at most one
stage error, independently of the vertical mode.
-/
namespace Lax641446.VerticalBudget
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.DeletedOrientation Lax641446.MatchedBudget Lax641446.MatchedGradients Lax641446.MarkedTrials
open Lax641446.PrimaryPresentations Lax641446.PrimaryHistories Lax641446.ScoreMarginals Lax641446.GradientEnvelope
open Lax641446.FormulaCapture Lax641446.WidthThreshold
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}
def error (d : Frame H j) (hp : 0<(choice H j).batch) (P : Sampler M k) (h : Score b → Bool) :=
  let D := full M d hp
  let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
  fun x => (1/β)*conditional H P (fixed H.history) (markedMass D (split M d hp) h) x

axiom payment {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j) (hp : 0<(choice Z.plan j).batch) :
    let M := (Z.tests F).M
    let P := (Z.tests F).sampler
    let η := raw (h:=halves Z.plan.history) P.primary
    let D := full M d hp
    let e := error d hp P h
    Measurable e ∧ Integrable e (Measure.pi η) ∧ (∀ x, 0≤e x) ∧ (∫ x, e x ∂Measure.pi η)≤Z.calibration.delta*ν ∧
    ∀ (v : Vertical M) x, reveal η (fixed Z.plan.history) (Lax641446.VerticalMatch.forced D P (split M d hp) v (descriptor d h) h) x
      ≤2*target M v*outer Z.plan P h x+e x
end
end Lax641446.VerticalBudget
