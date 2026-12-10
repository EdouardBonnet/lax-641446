import Lax641446.ExteriorHistories

/-!
---
title: Exterior averages with independent slots and path data
type: lemma
---
Integrate a bounded measurable lookup on the conditional history and
additional independent randomness. The result is jointly measurable
in the exterior and lookup parameter. Averaging the exterior restores
the ordinary joint law.
-/
namespace Lax641446.ExteriorIntegration
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.PrimaryHistories Lax641446.PrimaryPresentations
open Lax641446.ForcedProjections Lax641446.FormulaCapture
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {A T : Type} [MeasurableSpace A] [MeasurableSpace T]
def average (H : Plan U k) (P : Sampler M k) (η : Measure A) (f : T × History H M × A → ℝ)
    (x : Labels b k H.history) (t : T) := ∫ z, f (t,z) ∂(Lax641446.ExteriorHistories.law H P x).prod η

axiom parameter (H : Plan U k) (P : Sampler M k) (η : Measure A) [IsProbabilityMeasure η] (f : T × History H M × A → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ z, |f z|≤C) :
    Measurable (Function.uncurry (average H P η f)) ∧ ∀ x t, |average H P η f x t|≤C

axiom mean (H : Plan U k) (P : Sampler M k) (η : Measure A) [IsProbabilityMeasure η] (f : History H M × A → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ z, |f z|≤C) :
    (∫ x, (∫ y, f y ∂(Lax641446.ExteriorHistories.law H P x).prod η) ∂Measure.pi (raw P.primary))=
      ∫ y, f y ∂(Lax641446.FrozenScoreExperiment.law P 0 H.history).prod η
end
end Lax641446.ExteriorIntegration
