import Lax641446.EndpointCosts

/-!
---
title: The ordered and amplitude modes on their prescribed predicate laws
type: lemma
---
The ordered endpoint costs integrate the upper and reversed lower
comparisons over the same ordered predicate pair. Each of the two
amplitude modes draws the conjunction and amplitude independently.
The interpolation time drops out of each fixed endpoint.
-/
namespace Lax641446.WidthModeCosts
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.PrimaryHistories Lax641446.SignedLookups Lax641446.EndpointCosts
open Lax641446.WidthThreshold Lax641446.EntropyRounding
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}
axiom ordered (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (h : Score b → Bool) (x : Labels b k H.history) (j : Ordered M) :
    cost D P σ h (.inr (.inl (j,true))) x=mean (Lax641446.WidthThreshold.ordered M j) (fun p => expense D P σ h x (high p.1) (high p.2)) ∧
    cost D P σ h (.inr (.inl (j,false))) x=mean (Lax641446.WidthThreshold.ordered M j) (fun p => expense D P σ h x (low p.2) (low p.1))

axiom amplitude (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (x : Labels b k H.history) :
    cost D P σ h (.inr (.inr true)) x=mean (vertical M none) (fun r => ∫ a, expense D P σ h x (low r) (atAmp r a) ∂Lax641446.PrimaryScoreLaw.amplitude) ∧
    cost D P σ h (.inr (.inr false)) x=mean (vertical M none) (fun r => ∫ a, expense D P σ h x (atAmp r a) (high r) ∂Lax641446.PrimaryScoreLaw.amplitude)
end
end Lax641446.WidthModeCosts
