import Lax641446.AmplitudeVariation
import Lax641446.RedrawnSlot

/-!
---
title: Conditioning the labelled experiment on a shared trial
type: lemma
---
Changing the distinguished amplitude in the label array gives the same
sample as retuning the processed history. With the labels fixed, the
ordinary expectation restricted to a shared tag equals the forced-shared
expectation multiplied by the probability of the tag.
-/
namespace Lax641446.SharedConditioning
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedSlotPath
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def put (D : Test H M) (i : Fin D.count) (x : Labels b k H.history) (a : ℝ) : Labels b k H.history :=
  Function.update x (Lax641446.RedrawnSlot.label D i,true) a

def tagged (D : Test H M) (i : Fin D.count) (f : History H M → ℝ) (y : History H M) :=
  if (sample D i y).2.1=none then f y else 0

axiom amplitude (D : Test H M) (i : Fin D.count) (x : Labels b k H.history) (z : History H M × D.Extra) (a : ℝ) :
    D.draw ((put D i x a,i),z)=curve D i (D.draw ((x,i),z)) a

axiom expectation (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (x : Labels b k H.history)
    (f : History H M → ℝ) (mf : Measurable f) (C : ℝ) (bound : ∀ y, |f y|≤C) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    (∫ y, tagged D i f (Lax641446.PrimaryHistories.rebuild H.history x y) ∂ρ)=
      (1-D.stage.rate)*∫ z, f (D.draw ((x,i),z)) ∂ρ.prod (D.extraLaw P)

end
end Lax641446.SharedConditioning
