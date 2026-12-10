import Lax641446.SharedSlotPath
import Lax641446.ExteriorCoordinates

/-!
---
title: Differentiating a replacement path on the rebuilt fine history
type: lemma
---
Fix the replacement questions, descriptor and amplitude in one slot.
Changing the interpolation time keeps all query partitions fixed.
The derivative reads the gradient of that same fine history against
the difference of the actual path endpoints on each occupied cell.
An empty cell has zero gradient.
-/
namespace Lax641446.TimedSlot
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.HistoryNoise
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScoreCells
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.ScorePathMenu
open Lax641446.HistoryMarks Lax641446.ExteriorCoordinates Lax641446.FiniteWeights
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def atTime {J : ℕ} (y : Sample M k J) (u : ℝ) : Sample M k J := (y.1,y.2.1,y.2.2.1,y.2.2.2.1,u)

def move (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (x : World M k l (pre++s::post)) (u : ℝ) :=
  install l pre s post i (atTime (pick l pre s post x i) u) x

def curve (D : Test H M) (i : Fin D.count) (x : History H M) (u : ℝ) : History H M :=
  (x.1,D.split.symm ▸ move 0 D.pre D.stage D.post (D.slot i) (D.split ▸ x.2) u)

def slope (D : Test H M) (i : Fin D.count) (x : History H M) (w : Assignment b) :=
  let o := previous Fin.elim0 D.pre D.stage D.post (D.split ▸ x.2)
  let y := Lax641446.SharedSlotPath.sample D i x
  trialScore o (atTime y 1) w-trialScore o (atTime y 0) w

def velocity (D : Test H M) (i : Fin D.count) (x : History H M) (c : Fin (count k H.history (D.pre.length+1))) :=
  if yes : ∃ w, Lax641446.HistoryPath.address H.history (D.pre.length+1) x w=c then slope D i x yes.choose else 0

axiom cells (D : Test H M) (i : Fin D.count) (x : History H M) (w : Assignment b) :
    velocity D i x (Lax641446.HistoryPath.address H.history (D.pre.length+1) x w)=slope D i x w

axiom change (D : Test H M) (i : Fin D.count) (x : History H M) (u v : ℝ) :
    let js := H.history
    let t := D.pre.length+1
    (∀ w, Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (curve D i x u) w=
      Lax641446.FrozenScoreExperiment.score Fin.elim0 js t (curve D i x v) w+D.stage.scale*(u-v)*slope D i x w) ∧
    (∀ r l, shift Fin.elim0 js l (curve D i x u).2 r=shift Fin.elim0 js l x.2 r) ∧
    (∀ w, Lax641446.HistoryPath.address js t (curve D i x u) w=Lax641446.HistoryPath.address js t x w)

axiom derivative (D : Test H M) (i : Fin D.count) (x : History H M) (h : Score b → Bool) (mh : Measurable h) (u : ℝ) :
    let t := D.pre.length+1
    HasDerivAt (fun a => Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x a))
      (D.stage.scale*∑ c, velocity D i x c*vector (M:=M) H h t (curve D i x u) c) u

axiom empty (H : Plan U k) (t : ℕ) (valid : t≤H.history.length) (x : History H M) (h : Score b → Bool)
    (mh : Measurable h) (c : Fin (count k H.history t)) (unoccupied : ∀ w, Lax641446.HistoryPath.address H.history t x w≠c) :
    vector (M:=M) H h t x c=0

end
end Lax641446.TimedSlot
