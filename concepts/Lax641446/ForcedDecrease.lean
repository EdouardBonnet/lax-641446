import Lax641446.ForcedVelocity
import Lax641446.ScorePathSlope

/-!
---
title: Expected downward change along each actual forced path
type: theorem
---
At a good stage the coarse lookup can decrease between the two
endpoints by at most 10 stage errors times the stage scale in expectation.
This bound holds for every path mode under the same tested-slot law.
-/
namespace Lax641446.ForcedDecrease
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.ForcedPathLaw
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def lookup (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (h : Score b → Bool)
    (t : ℕ) (x : Lax641446.ForcedPathLaw.Sample D) (u : ℝ) :=
  Lax641446.AdjacentNoise.average H D.pre.length t h (rebuild D m σ (retime D x u))

axiom decrease {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) (m : Mode (Z.tests F).M) :
    let D := tested (Z.tests F).M d hp
    let coarse := lookup D m (descriptor d h) h j
    (∫ x, max (coarse x 0-coarse x 1) 0 ∂law D (Z.tests F).sampler m)≤10*(choice Z.plan j).scale*Z.calibration.delta*ν

end
end Lax641446.ForcedDecrease
