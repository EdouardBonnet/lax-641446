import Lax641446.ResamplingSignal

/-!
---
title: Capturing amplitude energy from the realized formula comparison
type: theorem
---
Index the funded full slots by their stage and their position within it,
preserving the scale of each slot. A low-cost lookup on the actual
resampling template then has an amplitude signal of the calibrated
size after half of every stage is frozen.
-/
namespace Lax641446.FormulaCapture
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreCapture Lax641446.FundedHistory Lax641446.FormulaSchedule
open Lax641446.FormulaDemand Lax641446.ScoreTestParameters Lax641446.GapReduction Lax641446.FiniteWeights
open Lax641446.RoundedScores Lax641446.PrimaryScoreCoordinates Lax641446.DemandTemplate
noncomputable section

def halves (js : List Stage) (j : Fin js.length) := (js.get j).count
def stageWeights (js : List Stage) := Lax641446.DemandSlots.scales (Lax641446.FrozenScoreExperiment.stages js)

axiom layout (js : List Stage) : ∃ e : Slot (halves js) ≃ Fin (stageWeights js).length,
    ∀ s, (stageWeights js).get (e s) = (js.get s.1).scale

axiom captured {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H)) (h : Score E.bits → Bool) (mh : Measurable h) :
    let m := (Lax641446.FormulaDemand.template E G).average (fun s v => indicator (h (Lax641446.FormulaDemand.score E G s v)))
    let ν := m*(1-m)
    let U := Lax641446.ResamplingLaw.formula hq A H E G
    U.raw (fun X Y => disagree (h X) (h Y)) ≤ T q*ν →
    ∃ e : Slot (halves H.history) ≃ Fin (scales H).length,
      (∀ s, (scales H).get (e s) = (H.history.get s.1).scale) ∧
      capture q*ν ≤ Lax641446.ScoreCapture.captured (entry (predicateLaw E.publicSeeds.positive E.publicSeeds.primary))
        (fun v => indicator (h (Lax641446.PrimaryScoreCoordinates.score (scales H) e v)))

end
end Lax641446.FormulaCapture
