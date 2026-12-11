import Lax641446.VerticalMatch
import Lax641446.ForcedDecrease

/-!
---
title: Absolute change on a vertical path with its actual hit indicator
type: lemma
---
In a vertical mode the cell speed has magnitude 2 on a hit and 0 on a
miss. The fine lookup can change only on the hit cells. Integrating
the gradient along the path and converting both endpoints to coarse
smoothing bounds the absolute change of the coarse lookup.
-/
namespace Lax641446.VerticalPath
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.ScorePathMenu Lax641446.AdaptiveSlot
open Lax641446.AdaptiveEndpoints Lax641446.ForcedPathLaw Lax641446.TimedSlot Lax641446.WidthThreshold Lax641446.FiniteWeights
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

axiom speed (D : Test H M) (v : Vertical M) (σ : History H M → Descriptor D) (x : Lax641446.ForcedPathLaw.Sample D) (u : ℝ)
    (c : Fin (count k H.history (D.pre.length+1))) :
    let y := rebuild D (.inl v) σ x
    let yu := rebuild D (.inl v) σ (retime D x u)
    |velocity D x.1.2 y c|≤2*indicator (Lax641446.VerticalMatch.hit D x.1.2 yu c)

axiom change (D : Test H M) (P : Sampler M k) (v : Vertical M) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (sc : 0≤D.stage.scale) (x : Lax641446.ForcedPathLaw.Sample D) :
    let y := fun u => rebuild D (.inl v) σ (retime D x u)
    let f := Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length x
    |f 1-f 0|≤difference H D.pre.length h (y 0)+difference H D.pre.length h (y 1)+
      2*D.stage.scale*(∫ u, Lax641446.VerticalMatch.mass D x.1.2 h (y u) ∂time)
end
end Lax641446.VerticalPath
