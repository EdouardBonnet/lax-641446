import Lax641446.HistoryVariation
import Lax641446.WeightedComparison

/-!
---
title: Comparing successive smoothing levels on a rebuilt history
type: construction
---
Use one updated history at both endpoints and draw all smoothing noises
jointly. Adding its new noise coordinate costs at most the funded radius
at each assignment. Averaging a lookup over those noises transfers
the numerical cost to the difference of its two smoothed values.
-/
namespace Lax641446.AdjacentNoise
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights
open scoped NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

abbrev History (M : Tests b) (k : ℕ) (js : List Stage) := Lax641446.FrozenScoreExperiment.Sample M k 0 js

def score (js : List Stage) (j t : ℕ) (z : WorldPair M k js) : Score b :=
  Lax641446.FrozenScoreExperiment.score Fin.elim0 js (j+1) z.1 + Lax641446.HistoryNoise.shift Fin.elim0 js t z.1.2 z.2

def average (H : Plan U k) (j t : ℕ) (h : Score b → Bool) (x : History M k H.history) :=
  ∫ z, indicator (h (score H.history j t (x,z))) ∂Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius

axiom realized (H : Plan U k) (P : Sampler M k) (j : ℕ) (valid : j<U.stages)
    (Q : Measure (History M k H.history)) [IsProbabilityMeasure Q] (c : ℝ≥0) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (B : ℝ)
    (bound : ∀ᵐ x ∂Q, ∀ w, |Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history (j+1) x w|≤B)
    (room : ∀ t ∈ [j,j+1], B + Lax641446.HistoryNoise.budget H.history H.radius t≤R) :
    let μ := Q.prod (Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius)
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)=c ∧
      (∀ g : Score b → Score b → ℝ, Measurable (Function.uncurry g) →
        Integrable (fun z => g (score H.history j j z) (score H.history j (j+1) z)) μ →
        S.raw g=c*∫ z, g (score H.history j j z) (score H.history j (j+1) z) ∂μ) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)≤c*H.radius (j+1)) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*(∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ S.raw (fun X Y => disagree (h X) (h Y))

end
end Lax641446.AdjacentNoise
