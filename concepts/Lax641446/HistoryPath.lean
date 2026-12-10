import Lax641446.GradientChain

/-!
---
title: Differentiating the fully smoothed lookup on a fixed history
type: lemma
---
Translate every assignment by the velocity of its recorded cell. The
fine noise makes this a differentiable real path, even when the lookup
is merely measurable. At the unshifted score its derivative uses the
same conditional gradient vector as the orientation estimates.
-/
namespace Lax641446.HistoryPath
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing Lax641446.GradientChain
open Lax641446.CumulativeComparison Lax641446.FiniteWeights Lax641446.ScoreFunding Lax641446.FundedHistory
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

def address (js : List Stage) (t : ℕ) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (w : Assignment b) : Fin (count k js t) :=
  Lax641446.GradientChain.normalize _ (cell (Lax641446.HistoryVariation.levelNames Fin.elim0 js t x.2) w)

def value (js : List Stage) (ξ : ℕ → ℝ) (t : ℕ) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js)
    (B : Score b) (h : Score b → Bool) (v : Vec (count k js t)) :=
  ∫ r, indicator (h (fun w => B w+shift Fin.elim0 js t x.2 r w+v (address js t x w))) ∂noiseLaw k 0 js ξ

def preceding (js : List Stage) (ξ : ℕ → ℝ) (t : ℕ) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js)
    (B : Score b) (h : Score b → Bool) (v : Vec (count k js t)) :=
  ∫ r, indicator (h (fun w => B w+Lax641446.HistoryProjection.prefixShift js t (x,r) w+v (address js t x w))) ∂noiseLaw k 0 js ξ

axiom smoothing (js : List Stage) (ξ : ℕ → ℝ) (pos : ∀ j, 0<ξ j) (t : ℕ) (valid : t≤js.length)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (B : Score b) (h : Score b → Bool) (mh : Measurable h) :
    value js ξ t x B h=Lax641446.CellSmoothing.smoothed (ξ t) (preceding js ξ t x B h)

axiom derivative (H : Plan U k) (t : ℕ) (valid : t≤H.history.length) (h : Score b → Bool) (mh : Measurable h)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 H.history) (d : Vec (count k H.history t)) :
    HasDerivAt (fun a : ℝ => value H.history H.radius t x (Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history t x) h (a • d))
      (∑ i, d i*vector (M:=M) H h t x i) 0

end
end Lax641446.HistoryPath
