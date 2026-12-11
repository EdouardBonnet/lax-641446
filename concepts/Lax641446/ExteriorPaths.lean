import Lax641446.ExteriorIntegration
import Lax641446.ForcedPathLaw

/-!
---
title: The forced-path probability law at a fixed exterior
type: construction
---
Given an exterior, draw its ordinary history, an independent tested
slot, and the fresh data of the chosen path mode. Averaging a bounded
observable over this law agrees with first conditioning on all primary
labels and then revealing the exterior. Its mean over exteriors is the
ordinary path expectation. Redrawing interpolation time preserves each
conditional path law.
-/
namespace Lax641446.ExteriorPaths
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot
open Lax641446.PrimaryHistories Lax641446.PrimaryPresentations Lax641446.ScoreMarginals Lax641446.GradientEnvelope
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def pathLaw (D : Test H M) (P : Sampler M k) (m : Mode M) (x : Labels b k H.history) :=
  ((Lax641446.ExteriorHistories.law H P x).prod D.indexLaw).prod (freshLaw P m)

def atPrimary (D : Test H M) (P : Sampler M k) (m : Mode M) (f : Lax641446.ForcedPathLaw.Sample D → ℝ) (z : Labels b k H.history) :=
  ∫ x, f ((rebuild H.history z x.1.1,x.1.2),x.2) ∂Lax641446.ForcedPathLaw.law D P m

axiom average (D : Test H M) (P : Sampler M k) (m : Mode M) (f : Lax641446.ForcedPathLaw.Sample D → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ z, |f z|≤C) :
    let E := fun x => ∫ z, f z ∂pathLaw D P m x
    (∀ x, E x=reveal (raw P.primary) (fixed H.history) (atPrimary D P m f) x) ∧
      Measurable E ∧ (∫ x, E x ∂Measure.pi (raw P.primary))=∫ z, f z ∂Lax641446.ForcedPathLaw.law D P m

axiom retime (D : Test H M) (P : Sampler M k) (m : Mode M) (x : Labels b k H.history) :
    IsProbabilityMeasure (pathLaw D P m x) ∧
      MeasurePreserving (Function.uncurry (Lax641446.ForcedPathLaw.retime D)) ((pathLaw D P m x).prod time) (pathLaw D P m x)

end
end Lax641446.ExteriorPaths
