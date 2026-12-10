import Lax641446.ExteriorCoordinates
import Lax641446.SelectedStage

/-!
---
title: The common coarse response as a function of the predicate
type: theorem
---
Condition on the exterior and the distinguished primary pair. In the
coarse lookup the chosen shared slot contributes its evaluated predicate
times its amplitude. The other slots and the preceding smoothing noise
give a single deleted-score law, common to all slots. Centering the lookup
therefore gives a response depending on the actual predicate and amplitude.
-/
namespace Lax641446.SharedLookupKernel
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.PrimaryHistories Lax641446.ForcedProjections Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.ScoreMarginals Lax641446.SharedStages Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorCoordinates Lax641446.FiniteWeights
open scoped Classical
noncomputable section
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def backgroundLaw (D : Test H M) (P : Sampler M k) (x : Labels b k H.history) : Measure (Score b) :=
  Lax641446.CoarseBackground.kernel P Fin.elim0 D.pre D.stage D.post (frozenScore H.history x) H.radius (D.stage.count-1)

def value (D : Test H M) (P : Sampler M k) (h : Score b → Bool) (x : Labels b k H.history)
    (r : Predicate b) (a : ℝ) :=
  ∫ B, indicator (h (Lax641446.DeletedBackgrounds.translate D.stage.scale a r B)) ∂backgroundLaw D P x

def response (D : Test H M) (P : Sampler M k) (h : Score b → Bool) (x : Labels b k H.history)
    (r : Predicate b) (a : ℝ) :=
  (value D P h x r a-∫ u, value D P h x r u ∂Lax641446.PrimaryScoreLaw.amplitude)/D.stage.scale

axiom fixed (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count) (h : Score b → Bool)
    (mh : Measurable h) (x : Labels b k H.history) :
    let j := Lax641446.RedrawnSlot.label D i
    reveal (Lax641446.PrimaryPresentations.raw P.primary) (both (exterior H.history) j) (D.value P h D.pre.length i) x=
      value D P h x (x (j,false)).eval (x (j,true))

axiom common (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (j : Fin U.stages)
    (i : Fin (D.test j).count) (x : Labels b k H.history) :
    let s := D.slot ⟨j,i⟩
    Lax641446.SelectedStage.coarse D P h j i x=response (D.test j) P h x (x (s,false)).eval (x (s,true))
end
end Lax641446.SharedLookupKernel
