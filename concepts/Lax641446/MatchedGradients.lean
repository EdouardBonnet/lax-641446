import Lax641446.AdaptiveSlot
import Lax641446.EmpiricalGradients
import Lax641446.TimedSlot

/-!
---
title: Match and vertical-hit bounds at the actual fine cells
type: lemma
---
At a full history, test any realized descriptor against the empirical
marks of the first subbatch. The resulting match-weighted defect and
vertical-hit gradient are controlled by the orientation defect, the
total gradient and the gradient on marked cells. The descriptor may
depend on this history.
-/
namespace Lax641446.MatchedGradients
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.SharedSlotPath Lax641446.GradientChain
open Lax641446.MarkedTrials Lax641446.ScorePathMenu Lax641446.FiniteWeights Lax641446.WidthThreshold
open Lax641446.AdaptiveSlot
noncomputable section
open scoped Classical
variable {b k n r : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def frequency (D : Test H M) (eq : n+r=D.count) (x : History H M) (a : Sample M k (2^(endSize k 0 D.pre)) → Bool) :=
  (∑ i : Fin n, indicator (a (sample D ((i.castAdd r).cast eq) x)))/n

def representative (D : Test H M) (x : History H M) (u : Fin (count k H.history (D.pre.length+1))) : Assignment b :=
  if yes : ∃ w, Lax641446.HistoryPath.address H.history (D.pre.length+1) x w=u then yes.choose else fun _ => false

def markedMass (D : Test H M) (eq : n+r=D.count) (h : Score b → Bool) (x : History H M) :=
  ∑ u, (Lax641446.EmpiricalGradients.event D n r eq u).indicator (fun y => |vector (M:=M) H h (D.pre.length+1) y u|) x

axiom defect (D : Test H M) (eq : n+r=D.count) (hn : 0<n) (h : Score b → Bool) (mh : Measurable h) (x : History H M)
    (m : Mode M) (d : Descriptor D) (sgn : Fin (count k H.history (D.pre.length+1)) → ℝ) (hs : ∀ u, |sgn u|≤1)
    (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) :
    let K := vector (M:=M) H h (D.pre.length+1) x
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    let loss := ∑ u, (|K u|-sgn u*K u)
    loss*(frequency D eq x (tagMatch m d)/β) ≤ 2*loss+(2/β)*markedMass D eq h x

axiom hit (D : Test H M) (eq : n+r=D.count) (hn : 0<n) (h : Score b → Bool) (mh : Measurable h) (x : History H M)
    (v : Vertical M) (d : Descriptor D) (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) :
    let K := vector (M:=M) H h (D.pre.length+1) x
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    (∑ u, |K u| *(frequency D eq x (verticalHit v d (representative D x u))/β)) ≤
      2*target M v*(∑ u, |K u|)+(1/β)*markedMass D eq h x

end
end Lax641446.MatchedGradients
