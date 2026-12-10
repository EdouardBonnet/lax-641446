import Lax641446.HistoryPath
import Lax641446.ForcedProjections
import Lax641446.HistoryAmplitudes

/-!
---
title: Varying one shared primary amplitude on its sampled history
type: lemma
---
Vary the primary amplitude of one shared slot. Every query and
smoothing displacement stays fixed. The score changes on precisely
those cells where the primary predicate holds, at the scale of the
slot. Differentiation therefore reads the gradient used in the funded
comparisons on that very history.
-/
namespace Lax641446.SharedSlotPath
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.HistoryNoise
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScoreCells
open Lax641446.ForcedProjections Lax641446.FiniteWeights Lax641446.GradientChain Lax641446.HistoryPath
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def retune (l : ℕ) : (pre : List Stage) → (s : Stage) → (post : List Stage) →
    Fin s.count → ℝ → World M k l (pre++s::post) → World M k l (pre++s::post)
  | [], s, _, i, a, y =>
    (Lax641446.HistoryAmplitudes.insertTrial s y.1 i (y.1 i).1.1 a (y.1 i).2,y.2)
  | q::pre, s, post, i, a, y => (y.1,retune (nextSize k l q) pre s post i a y.2)

def sample (D : Test H M) (i : Fin D.count) (x : History H M) :=
  Lax641446.HistoryMarks.pick 0 D.pre D.stage D.post (D.split ▸ x.2) (D.slot i)

def curve (D : Test H M) (i : Fin D.count) (x : History H M) (a : ℝ) : History H M :=
  (x.1,D.split.symm ▸ retune 0 D.pre D.stage D.post (D.slot i) a (D.split ▸ x.2))

def hit (D : Test H M) (i : Fin D.count) (x : History H M) (u : Fin (count k H.history (D.pre.length+1))) : Bool :=
  decide (∃ w : Assignment b, Lax641446.HistoryPath.address H.history (D.pre.length+1) x w=u ∧ (sample D i x).1.1.eval w=true)

axiom cells (D : Test H M) (i : Fin D.count) (x : History H M) (w : Assignment b) :
    hit D i x (Lax641446.HistoryPath.address H.history (D.pre.length+1) x w)=(sample D i x).1.1.eval w

axiom change (D : Test H M) (i : Fin D.count) (x : History H M) (shared : (sample D i x).2.1=none)
    (a : ℝ) :
    let js := H.history
    let t := D.pre.length+1
    let y := curve D i x a
    (∀ w, Lax641446.FrozenScoreExperiment.score Fin.elim0 js t y w=Lax641446.FrozenScoreExperiment.score Fin.elim0 js t x w+
      D.stage.scale*(a-(sample D i x).1.2)*indicator ((sample D i x).1.1.eval w)) ∧
    (∀ r l, shift Fin.elim0 js l y.2 r=shift Fin.elim0 js l x.2 r) ∧
    (∀ w, Lax641446.HistoryPath.address js t y w=Lax641446.HistoryPath.address js t x w)

axiom derivative (D : Test H M) (i : Fin D.count) (x : History H M) (shared : (sample D i x).2.1=none)
    (h : Score b → Bool) (mh : Measurable h) (a : ℝ) :
    let t := D.pre.length+1
    HasDerivAt (fun u : ℝ => Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x u))
      (D.stage.scale*∑ z, indicator (hit D i x z)*vector (M:=M) H h t (curve D i x a) z) a

end
end Lax641446.SharedSlotPath
