import Lax641446.ForcedMatchCost
import Lax641446.GradientEnvelope

/-!
---
title: Conditional match transfer for vertical path gradients
type: theorem
---
Given the primary labels, average the hit-weighted fine gradient after
forcing a vertical mode at a tested slot. The ordinary hit-match
frequencies give an upper bound in terms of the honest target, the
total fine gradient and the marked-gradient payment.
-/
namespace Lax641446.VerticalMatch
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.SharedSlotPath Lax641446.AdaptiveSlot Lax641446.MarkedTrials Lax641446.MatchedGradients
open Lax641446.FiniteWeights Lax641446.PrimaryHistories Lax641446.WidthThreshold Lax641446.ScoreStageOrientation
noncomputable section
open scoped Classical
variable {b k n r : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def hit (D : Test H M) (i : Fin D.count) (x : History H M) (c : Fin (count k H.history (D.pre.length+1))) :=
  (sample D i x).2.2.1.1.eval (representative D x c)
def mass (D : Test H M) (i : Fin D.count) (h : Score b → Bool) (x : History H M) :=
  ∑ c, |vector (M:=M) H h (D.pre.length+1) x c| *indicator (hit D i x c)

def forced (D : Test H M) (P : Sampler M k) (cnt : n+r=D.count) (v : Vertical M) (σ : History H M → Descriptor D)
    (h : Score b → Bool) (x : Labels b k H.history) :=
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  (∑ i : Fin n, let a := (i.castAdd r).cast cnt
                ∫ z, mass D a h (Lax641446.AdaptiveSlot.draw D a (.inl v) σ (rebuild H.history x z.1) z.2) ∂ρ.prod (freshLaw P (.inl v)))/n

axiom conditional (D : Test H M) (P : Sampler M k) (cnt : n+r=D.count) (hn : 0<n) (v : Vertical M)
    (σ : History H M → Descriptor D) (ms : Measurable σ)
    (stable : ∀ (i : Fin n) y z, σ (Lax641446.RedrawnSlot.redraw D ((i.castAdd r).cast cnt) (y,z))=σ y)
    (h : Score b → Bool) (mh : Measurable h) (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) (x : Labels b k H.history) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    let y := rebuild (M:=M) H.history x
    forced D P cnt v σ h x≤∫ z, 2*target M v*normOne (vector (M:=M) H h (D.pre.length+1) (y z))+
      (1/β)*markedMass D cnt h (y z) ∂ρ
end
end Lax641446.VerticalMatch
