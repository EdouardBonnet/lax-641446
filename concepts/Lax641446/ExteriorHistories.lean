import Lax641446.SharedLookupKernel
import Lax641446.GradientEnvelope

/-!
---
title: The ordinary history law conditional on the frozen exterior
type: construction
---
Fix the frozen primary labels and amplitudes and redraw all other primary
coordinates and trial data. The resulting probability measure on histories
keeps the frozen score fixed and gives the ordinary law to the active world.
Averaging it over the exterior recovers the ordinary expectations.
-/
namespace Lax641446.ExteriorHistories
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.PrimaryHistories
open Lax641446.FormulaCapture Lax641446.PrimaryPresentations Lax641446.ForcedProjections Lax641446.ScoreMarginals Lax641446.GradientEnvelope
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

def restore (H : Plan U k) (x : Labels b k H.history) (z : Labels b k H.history × History H M) :=
  rebuild H.history (splice (fixed H.history) x z.1) z.2

def law (H : Plan U k) (P : Sampler M k) (x : Labels b k H.history) : Measure (History H M) :=
  ((Measure.pi (raw (h:=halves H.history) P.primary)).prod (Lax641446.FrozenScoreExperiment.law P 0 H.history)).map (restore H x)

axiom history (H : Plan U k) (P : Sampler M k) (x : Labels b k H.history) :
    IsProbabilityMeasure (law H P x) ∧ MeasurePreserving Prod.snd (law H P x) (worldLaw P 0 H.history) ∧
      ∀ᵐ z ∂law H P x, start 0 H.history z.1=Lax641446.ExteriorCoordinates.frozenScore H.history x

axiom expectation (H : Plan U k) (P : Sampler M k) (f : History H M → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ y, |f y|≤C) :
    (∀ x, (∫ y, f y ∂law H P x)=conditional H P (fixed H.history) f x) ∧
    Measurable (fun x => ∫ y, f y ∂law H P x) ∧
    (∫ x, (∫ y, f y ∂law H P x) ∂Measure.pi (raw P.primary))=∫ y, f y ∂Lax641446.FrozenScoreExperiment.law P 0 H.history

end
end Lax641446.ExteriorHistories
