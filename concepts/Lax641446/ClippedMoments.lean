import Lax641446.GradientEnvelope

/-!
---
title: The surviving second moment of the clipped amplitude signal
type: theorem
---
Clip the fine amplitude response on the common background event, then
project it onto the frozen exterior and its own labelled slot. The
projected response retains a fixed fraction of the captured second
moment. Its distance from the ordinary coarse response controls the
loss when selecting the stage.
-/
namespace Lax641446.ClippedMoments
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.FormulaComparisons Lax641446.ScoreAmplitudeBounds Lax641446.ScoreMarginals
open Lax641446.SharedStages Lax641446.PrimaryPresentations
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def clipped (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (B : ℝ) (i : Index D.test) :=
  (Lax641446.GradientEnvelope.kept H P h B).indicator (D.response P h true i)

def stageMoment (D : Family H M) (P : Sampler M k) (v : Index D.test → Labels b k H.history → ℝ) (j : Fin U.stages) :=
  (∑ i : Fin (D.test j).count, ∫ x, (v ⟨j,i⟩ x/(D.test j).stage.scale)^2 ∂Measure.pi (raw P.primary))/(D.test j).count

axiom scaling (D : Family H M) (P : Sampler M k) (v : Index D.test → Labels b k H.history → ℝ) :
    U.stages*U.p/2*D.energy P v ≤ ∑ j, stageMoment D P v j ∧
      (∑ j, stageMoment D P v j) ≤ 2*U.stages*U.p*D.energy P v

axiom signal {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (low : Estimates Z.plan (Z.tests F) h (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)) :
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
    let P := (Z.tests F).sampler
    let B := Lax641446.FormulaSchedule.clip q
    let c := Lax641446.FormulaSchedule.firstSignal q
    let p := Z.calibration.common.hit
    let m := Z.calibration.stages
    ∃ D : Family Z.plan (Z.tests F).M,
      let v := D.project P (clipped D P h B)
      let g := D.project P (D.response P h false)
      m*c*p*ν ≤ ∑ j, stageMoment D P v j ∧
        (∑ j, stageMoment D P (fun i x => v i x-g i x) j) ≤ m*c*p*ν/10

end
end Lax641446.ClippedMoments
