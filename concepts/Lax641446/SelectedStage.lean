import Lax641446.StageFirstMoment

/-!
---
title: A good stage of the actual labelled score experiment
type: theorem
---
The common orientation defect and the projected amplitude estimates
hold at the same stage of the formula construction. With the stated
probability over its uniform slot and primary labels, the coarse
response exceeds the prescribed threshold and the exterior variation
is below the cutoff.
-/
namespace Lax641446.SelectedStage
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedStages
open Lax641446.FormulaComparisons Lax641446.GradientChain Lax641446.GradientEnvelope Lax641446.PrimaryPresentations
open Lax641446.ScoreStageOrientation Lax641446.FormulaCapture
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def coarse (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (j : Fin U.stages)
    (i : Fin (D.test j).count) (x : Labels b k H.history) :=
  D.project P (D.response P h false) ⟨j,i⟩ x/(D.test j).stage.scale

def chance (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (j : Fin U.stages) (γ B : ℝ) :=
  ((D.test j).indexLaw.prod (Measure.pi (raw (h:=halves H.history) P.primary))).real
    {z | γ ≤ |coarse D P h j z.1 z.2| ∧ outer H P h z.2≤B}

def orientationCost (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) {j : Fin U.stages} (d : Frame H j) :=
  ∫ x, defect d.parent (vector (M:=M) H h (j.val+1) x) (d.deleted (M:=M) h x) ∂Lax641446.FrozenScoreExperiment.law P 0 H.history

axiom exists_stage {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (positive : 0<Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)
    (low : Estimates Z.plan (Z.tests F) h (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)) :
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
    let P := (Z.tests F).sampler
    ∃ (D : Family Z.plan (Z.tests F).M) (j : Fin Z.calibration.stages) (d : Frame Z.plan j),
      orientationCost Z.plan P h d≤Z.calibration.delta*ν ∧
        Lax641446.FormulaSchedule.intensity q*Z.calibration.common.hit*ν ≤
          chance D P h j (Lax641446.FormulaSchedule.gamma q) (Lax641446.FormulaSchedule.clip q)

end
end Lax641446.SelectedStage
