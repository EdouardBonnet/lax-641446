import Lax641446.LevelNoise
import Lax641446.ScoreStageOrientation

/-!
---
title: Averaged gradients on the full labelled history
type: lemma
---
Fix the two histories before averaging their numerical noises. The fine
derivative can be computed by independently drawing the parent noise.
Grouping these conditional derivatives by parent therefore costs at
most the projected comparison on the full experiment.
-/
namespace Lax641446.HistoryGradients
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing Lax641446.FrozenScoreExperiment
open Lax641446.HistoryProjection Lax641446.CumulativeComparison Lax641446.ProjectedGradients Lax641446.FiniteWeights
open Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.PresentedTrials
noncomputable section
variable {b k n : ℕ} {M : Tests b} {U : Parameters}

def lookup {Ω : Type} (B : Ω → Score b) (c : Ω → Assignment b → Fin n) (h : Score b → Bool) (z : Ω × Vec n) :=
  indicator (h (fun w => B z.1 w+z.2 (c z.1 w)))

def average {js : List Stage} (ξ : ℕ → ℝ) (t : ℕ) (B : WorldPair M k js → Score b)
    (c : WorldPair M k js → Assignment b → Fin n) (h : Score b → Bool)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (i : Fin n) :=
  ∫ r, gradient (ξ t) (fun v => lookup B c h ((x,r),v)) 0 i ∂noiseLaw k 0 js ξ

axiom parent_noise (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) (h : Score b → Bool) (mh : Measurable h)
    (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) (i : Fin (2^(nextSize k (endSize k 0 pre) s))) :
    let j := pre.length
    let c := refined js pre s post eq
    let B := base (M:=M) (k:=k) js j (j+1)
    average ξ (j+1) (base js (j+1) (j+1)) c h x i =
      ∫ r, gradient (ξ (j+1)) (earlier (parentIndex k pre s) (ξ j) (fun v => lookup B c h ((x,r),v))) 0 i ∂noiseLaw k 0 js ξ

axiom comparison (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count))) (h : Score b → Bool) (mh : Measurable h) :
    let j := pre.length
    let c := refined (M:=M) (k:=k) H.history pre s post eq
    let π := parentIndex k pre s
    let fine := average H.radius (j+1) (base H.history (j+1) (j+1)) c h
    let old := average H.radius j (coarse H.history pre s post eq erased) (fun z w => π (c z w)) h
    let error := fun x => Lax641446.ScoreStageOrientation.normOne (fun i => Lax641446.ScoreStageOrientation.group π (fine x) i-old x i)
    Integrable error (Lax641446.FrozenScoreExperiment.law P 0 H.history) ∧
      (∫ x, error x ∂Lax641446.FrozenScoreExperiment.law P 0 H.history) ≤
      ∫ z, defect H.history pre s post eq erased (H.radius j) (H.radius (j+1)) h z ∂Lax641446.CumulativeComparison.law H P

end
end Lax641446.HistoryGradients
