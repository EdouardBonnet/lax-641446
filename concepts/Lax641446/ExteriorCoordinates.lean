import Lax641446.CoarseBackground
import Lax641446.SharedStages

/-!
---
title: Fixing the labelled exterior and one primary slot
type: lemma
---
After conditioning on the frozen slots and the distinguished primary pair,
the frozen score is a deterministic function of the exterior. The active
history is the ordinary restored history with the full distinguished draw
replaced. This replacement changes one entry of the current batch and
preserves the outside sample used by the coarse lookup.
-/
namespace Lax641446.ExteriorCoordinates
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.PrimaryHistories Lax641446.ForcedProjections Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.ScoreMarginals Lax641446.SharedStages Lax641446.ScoreFunding Lax641446.FundedHistory
open scoped Classical
noncomputable section
variable {b k l : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def frozenScore (js : List Stage) (x : Labels b k js) (w : Assignment b) :=
  ∑ i : HalfSlot js, let j := halvesEquiv (halves js) (.inl i)
                     (js.get i.1).scale*x (j,true)*Lax641446.FiniteWeights.indicator ((x (j,false)).eval w)

def install (l : ℕ) : (pre : List Stage) → (s : Stage) → (post : List Stage) → Fin s.count →
    Sample M k (2^(endSize k l pre)) → World M k l (pre++s::post) → World M k l (pre++s::post)
  | [], _, _, i, t, x => (Function.update x.1 i t,x.2)
  | q::pre, s, post, i, t, x => (x.1,install (nextSize k l q) pre s post i t x.2)

axiom coordinates (D : Test H M) (i : Fin D.count) (x y : Labels b k H.history) (z : History H M × D.Extra) :
    let j := Lax641446.RedrawnSlot.label D i
    let v := splice (both (exterior H.history) j) x y
    let h := D.draw ((v,i),z)
    let w := Lax641446.PrimaryHistories.rebuild H.history y z.1
    let trial := Lax641446.ForcedHistory.force D.req z.2.1 z.2.2
    start 0 H.history h.1=frozenScore H.history x ∧
      (D.split ▸ h.2) = install 0 D.pre D.stage D.post (D.slot i) ((x (j,false),x (j,true)),trial) (D.split ▸ w.2)

axiom separate (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (t : Sample M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) (r : Noise k l (pre++s::post)) :
    let z := Lax641446.CoarseBackground.separate l pre s post (x,r)
    Lax641446.CoarseBackground.separate l pre s post (install l pre s post i t x,r)=
      (z.1,Function.update z.2 i t)
end
end Lax641446.ExteriorCoordinates
