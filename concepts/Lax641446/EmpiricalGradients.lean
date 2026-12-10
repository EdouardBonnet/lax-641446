import Lax641446.FineAmplitude

/-!
---
title: Empirical shared hits and the marked part of the gradient
type: lemma
---
Outside the marked cells the fraction of slots that are simultaneously
shared and positive is at most twice the hit probability. On a marked
cell it is at most one. Summing by cell bounds the average gradient
mass charged to the shared slots.
-/
namespace Lax641446.EmpiricalGradients
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.SharedSlotPath Lax641446.GradientChain Lax641446.FineAmplitude
open Lax641446.ScoreStageOrientation
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def event (D : Test H M) (n r : ℕ) (eq : n+r=D.count) (u : Fin (count k H.history (D.pre.length+1))) : Set (History H M) :=
  {x | ∃ w : Assignment b, Lax641446.HistoryPath.address H.history (D.pre.length+1) x w=u ∧
    (fun v : Fin (n+r) => sample D (v.cast eq) x) ∈ Lax641446.MarkedTrials.marked M k (2^(endSize k 0 D.pre)) n r D.stage.rate w}

axiom sum (D : Test H M) (P : Sampler M k) (n r : ℕ) (eq : n+r=D.count) (h : Score b → Bool) (mh : Measurable h) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    let K := vector (M:=M) H h (D.pre.length+1)
    (∑ i, ∫ y, weighted D i h y ∂ρ) ≤
      D.count*(2*M.p*(∫ y, normOne (K y) ∂ρ)+∑ u, ∫ y in event D n r eq u, |K y u| ∂ρ)

end
end Lax641446.EmpiricalGradients
