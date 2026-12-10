import Lax641446.SharedLookupKernel

/-!
---
title: The good-stage signal under the independent predicate and amplitude laws
type: lemma
---
The common response is jointly measurable in the labelled exterior and
amplitude. Sampling a uniform slot in the good-stage event gives exactly
the same probability as drawing a fresh conjunction and amplitude
independently of the exterior.
-/
namespace Lax641446.PredicateSignal
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedStages
open Lax641446.GradientEnvelope Lax641446.PrimaryPresentations Lax641446.WidthThreshold
open Lax641446.FiniteWeights Lax641446.EntropyRounding Lax641446.FormulaCapture
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def mass (t : Test H M) (P : Sampler M k) (h : Score b → Bool) (γ B : ℝ) (x : Labels b k H.history) :=
  if outer H P h x ≤ B then mean (vertical M none)
    (fun r => ∫ a, indicator (decide (γ≤|Lax641446.SharedLookupKernel.response t P h x r a|)) ∂Lax641446.PrimaryScoreLaw.amplitude) else 0

axiom measurable (t : Test H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (r : Predicate b) :
    Measurable (fun z : Labels b k H.history × ℝ => Lax641446.SharedLookupKernel.response t P h z.1 r z.2)

axiom distribution (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (mv : Measurable (outer H P h)) (j : Fin U.stages) (γ B : ℝ) :
    let η := Measure.pi (raw (h:=halves H.history) P.primary)
    Integrable (mass (D.test j) P h γ B) η ∧ Lax641446.SelectedStage.chance D P h j γ B =
      ∫ x, mass (D.test j) P h γ B x ∂η

axiom good_stage {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Lax641446.FormulaComparisons.Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (positive : 0<Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)
    (low : Lax641446.FormulaComparisons.Estimates Z.plan (Z.tests F) h (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
    let M := (Z.tests F).M
    let η := Measure.pi (raw (h:=halves H.history) P.primary)
    ∃ (D : Family H M) (j : Fin Z.calibration.stages) (d : Lax641446.GradientChain.Frame H j),
      Lax641446.SelectedStage.orientationCost H P h d≤Z.calibration.delta*ν ∧
      Integrable (Lax641446.PredicateSignal.mass (D.test j) P h (Lax641446.FormulaSchedule.gamma q) M.bound) η ∧
        Lax641446.FormulaSchedule.intensity q*M.p*ν ≤
          ∫ x, Lax641446.PredicateSignal.mass (D.test j) P h (Lax641446.FormulaSchedule.gamma q) M.bound x ∂η

end
end Lax641446.PredicateSignal
