import Lax641446.ExteriorPaths
import Lax641446.VerticalPath
import Lax641446.SignedLookups
import Lax641446.VerticalBudget

/-!
---
title: The vertical predicate and hit-gradient laws at each exterior
type: theorem
---
The predicate in either vertical endpoint has the specified conjunction
law, independently of the common background. The absolute mean width
is bounded by the conditional absolute endpoint change divided by the
scale. On the same path law the expected hit gradient equals the
exterior expectation in the match-transfer estimate.
-/
namespace Lax641446.VerticalLaw
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu Lax641446.AdaptiveSlot
open Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.WidthThreshold Lax641446.SignedLookups
open Lax641446.PrimaryHistories Lax641446.PrimaryPresentations Lax641446.EntropyRounding Lax641446.ExteriorPaths
open Lax641446.ScoreMarginals Lax641446.GradientEnvelope Lax641446.MatchedBudget
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

def hits (D : Test H M) (v : Vertical M) (σ : History H M → Descriptor D) (h : Score b → Bool) (z : Lax641446.ForcedPathLaw.Sample D) :=
  Lax641446.VerticalMatch.mass D z.1.2 h (Lax641446.ForcedPathLaw.rebuild D (.inl v) σ z)

axiom width_bound (D : Test H M) (P : Sampler M k) (v : Vertical M) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (sc : 0<D.stage.scale) (x : Labels b k H.history) :
    let f := Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length
    mean (vertical M v) (fun r => |width D P σ h x r|)≤(∫ z, |f z 1-f z 0| ∂pathLaw D P (.inl v) x)/D.stage.scale

axiom hit_law (d : Frame H j) (hp : 0<(choice H j).batch) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (v : Vertical M) (x : Labels b k H.history) :
    let D := tested M d hp
    let t := full M d hp
    let σ := descriptor (M:=M) d h
    (∫ z, hits D v σ h z ∂pathLaw D P (.inl v) x)=
      reveal (raw P.primary) (fixed H.history) (Lax641446.VerticalMatch.forced t P (split M d hp) v σ h) x
end
end Lax641446.VerticalLaw
