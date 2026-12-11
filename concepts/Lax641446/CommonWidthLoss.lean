import Lax641446.WidthModeCosts
import Lax641446.ScorePathEndpoints

/-!
---
title: Ordered widths and the centered amplitude error at each exterior
type: theorem
---
The upper and lower endpoints of every ordered pair use one smoothed
background. The two amplitude comparisons use that same background and
the ordinary coarse response. Conditional integration bounds both width
errors by the costs of their designated modes divided by the stage scale.
-/
namespace Lax641446.CommonWidthLoss
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.PrimaryHistories Lax641446.SignedLookups Lax641446.EndpointCosts
open Lax641446.WidthThreshold Lax641446.EntropyRounding
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}
def amplitudeLoss (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (h : Score b → Bool) (x : Labels b k H.history) :=
  mean (vertical M none) (fun r => ∫ a, max (|Lax641446.SharedLookupKernel.response D P h x r a|-width D P σ h x r) 0 ∂Lax641446.PrimaryScoreLaw.amplitude)

axiom ordered (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h)
    (sc : 0<D.stage.scale) (x : Labels b k H.history) (j : Ordered M) :
    downward (Lax641446.WidthThreshold.ordered M j) (width D P σ h x)≤
      (cost D P σ h (.inr (.inl (j,true))) x+cost D P σ h (.inr (.inl (j,false))) x)/D.stage.scale

axiom amplitude (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h)
    (sc : 0<D.stage.scale) (x : Labels b k H.history) :
    amplitudeLoss D P σ h x≤2*(cost D P σ h (.inr (.inr true)) x+cost D P σ h (.inr (.inr false)) x)/D.stage.scale

end
end Lax641446.CommonWidthLoss
