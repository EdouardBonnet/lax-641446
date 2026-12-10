import Lax641446.ScoreFunding
import Lax641446.HistoryNoise

/-!
---
title: Using the rational funding schedule in the sampled score history
type: construction
---
Read the chosen stages in chronological order and use exactly half of
each even stage for the active trials. The next funding decision uses
the size of the actual parent partition and its smoothing radius. The
independent demand and the cumulative comparison use this same schedule.
-/
namespace Lax641446.FundedHistory
open MeasureTheory Lax641446.ScoreFunding Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.RoundedScores Lax641446.ScoreKeys

def live (S : StageChoice) : Lax641446.ScoreHistory.Stage where
  count := S.slots/2
  scale := S.scale
  rate := max 0 (min 1 (S.replacement:ℝ))
  lower := le_max_left _ _
  upper := max_le zero_le_one (min_le_left _ _)

def size (k : ℕ) (ss : List StageChoice) := (ss.map fun S => S.slots/2*(3*k)).sum
def cells (k : ℕ) (ss : List StageChoice) := 2^(size k ss)

structure Plan (U : Parameters) (k : ℕ) where
  initial : ℚ
  choices : List StageChoice
  initial_pos : 0 < initial
  initial_cap : (initial:ℝ) ≤ U.cap
  length : choices.length=U.stages
  funded : U.Schedule (cells k) initial choices
  admissible : Lax641446.DemandSlots.Admissible U.p (choices.map StageChoice.stage)

def Plan.history {U : Parameters} {k : ℕ} (A : Plan U k) := A.choices.reverse.map live
def Plan.radius {U : Parameters} {k : ℕ} (A : Plan U k) : ℕ → ℝ
  | 0 => A.initial
  | i+1 => ((A.choices.reverse[i]?).map StageChoice.noise).getD A.initial

axiom exists_plan (U : Parameters) (k : ℕ) : Nonempty (Plan U k)

axiom at_stage {U : Parameters} {k : ℕ} (A : Plan U k) (before : List StageChoice) (S : StageChoice)
    (later : List StageChoice) (atStage : A.choices.reverse=before++S::later) :
    let J := 2^(Lax641446.ScoreHistory.endSize k 0 (before.map live))
    U.Funded J (15*(J:ℝ)/(8*((before.getLast?.map StageChoice.noise).getD A.initial:ℚ))) S

axiom stages {U : Parameters} {k : ℕ} (A : Plan U k) :
    A.history.length=U.stages ∧
    Lax641446.DemandSlots.Admissible U.p (Lax641446.FrozenScoreExperiment.stages A.history) ∧
    (∀ j∈A.history, j.count*j.scale^2*U.p*U.stages ≤ 4 ∧ Lax641446.ScoreHistory.allocation U.p U.stages j ≤ U.cap) ∧
    (∀ i, 0<A.radius i ∧ A.radius i≤U.cap)

axiom demand {U : Parameters} {k b : ℕ} (A : Plan U k) {M : Tests b} (P : Sampler M k)
    (old : Names b 0) (w : Assignment b) (g : ℝ → ℝ) (mg : Measurable g)
    (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (∫ x, g (Lax641446.FrozenScoreExperiment.score old A.history 0 x w) ∂Lax641446.FrozenScoreExperiment.law P 0 A.history) =
      Lax641446.TruthSlots.stack (Lax641446.WidthThreshold.vertical M none)
        (Lax641446.DemandSlots.scales (Lax641446.FrozenScoreExperiment.stages A.history)) (fun B => g (B w)) 0

axiom cumulative {U : Parameters} {k b : ℕ} (A : Plan U k) {M : Tests b} (P : Sampler M k)
    (old : Names b 0) (w : Assignment b) (j : ℕ) (valid : j<U.stages) :
    let law := (Lax641446.FrozenScoreExperiment.law P 0 A.history).prod (Lax641446.HistoryNoise.noiseLaw k 0 A.history A.radius)
    let d := fun z : Lax641446.FrozenScoreExperiment.Sample M k 0 A.history × Lax641446.HistoryNoise.Noise k 0 A.history =>
      Lax641446.FrozenScoreExperiment.score old A.history (j+1) z.1 w +
        Lax641446.HistoryNoise.shift old A.history j z.1.2 z.2 w - Lax641446.FrozenScoreExperiment.score old A.history 0 z.1 w
    U.T*U.stages/U.e*(∫ z, |d z| ∂law) ≤ U.budget/2

end Lax641446.FundedHistory
