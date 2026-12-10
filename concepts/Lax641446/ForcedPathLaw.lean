import Lax641446.AdaptiveEndpoints
import Lax641446.ForcedMatchCost

/-!
---
title: The tested-slot path with independent uniform interpolation time
type: construction
---
Select a tested slot uniformly, use the deleted orientation of the
ordinary history, and replace its trial with fresh data for the selected
mode. Redrawing only interpolation time preserves this experiment.
The funded fine defect and both endpoint errors hold on this one space.
-/
namespace Lax641446.ForcedPathLaw
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

abbrev Sample (D : Test H M) := (History H M × Fin D.count) × Fresh b k
def law (D : Test H M) (P : Sampler M k) (m : Mode M) : Measure (Sample D) :=
  ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod D.indexLaw).prod (freshLaw P m)

def rebuild (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (x : Sample D) :=
  Lax641446.AdaptiveSlot.draw D x.1.2 m σ x.1.1 x.2
def retime (D : Test H M) (x : Sample D) (u : ℝ) : Sample D := (x.1,x.2.1,x.2.2.1,u)

axiom uniform_time (D : Test H M) (P : Sampler M k) (m : Mode M) :
    MeasurePreserving (Function.uncurry (retime D)) ((law D P m).prod time) (law D P m)

axiom costs {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) (m : Mode (Z.tests F).M) :
    let D := tested (Z.tests F).M d hp
    let μ := law D (Z.tests F).sampler m
    let y := rebuild D m (descriptor d h)
    (∫ x, Lax641446.MatchedBudget.loss d h (y x) ∂μ)≤4*Z.calibration.delta*ν ∧
    ∀ side : Bool, (∫ x, difference Z.plan j h (y (retime D x (if side then 1 else 0))) ∂μ)
      ≤ (choice Z.plan j).scale * Z.calibration.delta * ν
end
end Lax641446.ForcedPathLaw
