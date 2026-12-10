import Lax641446.NamedComparison
import Lax641446.FundedHistory

/-!
---
title: The cumulative comparison on the sampled score history
type: construction
---
Compare the initial score to the updated score with all earlier noises.
Both scores read the frozen and active lists of bit names. A bounded
numerical comparison realizes the joint law and pays the funded truth
cost at every assignment.
-/
namespace Lax641446.CumulativeComparison
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ExteriorSelection
open Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.PresentedTrials
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

abbrev WorldPair (M : Tests b) (k : ℕ) (js : List Stage) :=
  Lax641446.FrozenScoreExperiment.Sample M k 0 js × Lax641446.HistoryNoise.Noise k 0 js

def law (H : Plan U k) (P : Sampler M k) :=
  (Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius)

def first (js : List Stage) (x : WorldPair M k js) :=
  Lax641446.FrozenScoreExperiment.score Fin.elim0 js 0 x.1

def second (js : List Stage) (j : ℕ) (x : WorldPair M k js) :=
  Lax641446.FrozenScoreExperiment.score Fin.elim0 js (j+1) x.1 +
    Lax641446.HistoryNoise.shift Fin.elim0 js j x.1.2 x.2

def weight (U : Parameters) := U.T*U.stages/U.e

def radius (H : Plan U k) (j : ℕ) :=
  2*(H.history.map (fun s => (s.count:ℝ)*|s.scale|)).sum + Lax641446.HistoryNoise.budget H.history H.radius j

def Represents (H : Plan U k) (P : Sampler M k) (j : ℕ) {a : ℕ} (S : Scheme b a) : Prop :=
  ∀ g : Score b → Score b → ℝ, Measurable (Function.uncurry g) →
    Integrable (fun x => g (first H.history x) (second H.history j x)) (law H P) →
    S.raw g = weight U * ∫ x, g (first H.history x) (second H.history j x) ∂law H P

axiom realized (H : Plan U k) (P : Sampler M k) (j : ℕ) (valid : j<U.stages) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : radius H j≤R) :
    ∃ S : Scheme b a, Represents H P j S ∧ S.bounded R ∧ S.raw (fun _ _ => 1)=weight U ∧
      (∀ w, S.raw (fun X Y => |Y w-X w|)≤U.budget/2) ∧
      S.seeds=(b+1)^(2*a) ∧ S.dimension=2*2^a

/-- Average the updated Boolean lookup over the preceding independent noise coordinates. -/
def smoothed (H : Plan U k) (j : ℕ) (h : Score b → Bool) (x : Lax641446.FrozenScoreExperiment.Sample M k 0 H.history) :=
  ∫ r, indicator (h (second H.history j (x,r))) ∂Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius

axiom transfer (H : Plan U k) (P : Sampler M k) (j : ℕ) {a : ℕ} (S : Scheme b a) (rep : Represents H P j S)
    (h : Score b → Bool) (mh : Measurable h) (ν : ℝ) (low : S.raw (fun X Y => disagree (h X) (h Y)) ≤ U.T*ν) :
    (∫ x, (indicator (h (Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history 0 x))-smoothed H j h x)^2
      ∂Lax641446.FrozenScoreExperiment.law P 0 H.history) ≤ U.e*ν/U.stages

end
end Lax641446.CumulativeComparison
