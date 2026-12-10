import Lax641446.SharedConditioning

/-!
---
title: Conditional bound for a fine amplitude component
type: lemma
---
The change between two supported amplitudes is controlled by the
shared gradient mass averaged over a fresh amplitude. Centering the
fine lookup over the unrevealed coordinates bounds its distinguished
amplitude component by the conditional mass in the ordinary history.
-/
namespace Lax641446.FineAmplitude
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedConditioning
open Lax641446.ScoreCapture Lax641446.ScoreAmplitudeBounds Lax641446.PrimaryPresentations Lax641446.FormulaCapture
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def weighted (D : Test H M) (i : Fin D.count) (h : Score b → Bool) := tagged D i (Lax641446.AmplitudeVariation.mass D i h)

def ordinaryMass (D : Test H M) (P : Sampler M k) (i : Fin D.count) (h : Score b → Bool) (x : Labels b k H.history) :=
  ∫ y, weighted D i h (Lax641446.PrimaryHistories.rebuild H.history x y) ∂Lax641446.FrozenScoreExperiment.law P 0 H.history

axiom endpoints (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (h : Score b → Bool)
    (mh : Measurable h) (x : Labels b k H.history) (a b' : ℝ) (ha : |a|≤1) (hb : |b'|≤1) :
    let V := D.value P h (D.pre.length+1) i
    (1-D.stage.rate) * |V (put D i x a)-V (put D i x b')| ≤
      4 * |D.stage.scale| * ∫ u, ordinaryMass D P i h (put D i x u) ∂Lax641446.PrimaryScoreLaw.amplitude

axiom component (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (h : Score b → Bool)
    (mh : Measurable h) (F : Finset (Slot (halves H.history))) (x : Labels b k H.history)
    (support : |x (Lax641446.RedrawnSlot.label D i,true)|≤1) :
    let v := D.value P h (D.pre.length+1) i
    (1-D.stage.rate) * |basic (raw P.primary) F (Lax641446.RedrawnSlot.label D i) v x| ≤
      4 * |D.stage.scale| * Lax641446.GradientEnvelope.conditional H P (background F) (weighted D i h) x
end
end Lax641446.FineAmplitude
