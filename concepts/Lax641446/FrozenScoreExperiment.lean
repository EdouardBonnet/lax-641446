import Lax641446.ScoreHistory

/-!
---
title: Restoring the frozen primary slots to the score experiment
type: construction
---
At each stage the frozen and unfrozen halves have the same number of
independent primary slots of the same scale. The frozen half supplies
one fixed background throughout the history. Only the unfrozen half
changes the partitions that determine later replacement descriptors.
-/
namespace Lax641446.FrozenScoreExperiment
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.ScoreHistory
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
noncomputable section
variable {b k : ℕ}

abbrev Sample (M : Tests b) (k l : ℕ) (js : List Stage) := World M k 0 js × World M k l js
def law {M : Tests b} (P : Sampler M k) (l : ℕ) (js : List Stage) : Measure (Sample M k l js) :=
  (worldLaw P 0 js).prod (worldLaw P l js)

def score {M : Tests b} {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ) (x : Sample M k l js) :=
  start 0 js x.1 + after old js t x.2

def stages (js : List Stage) : List Lax641446.DemandSlots.Stage := js.map (fun j => ⟨2*j.count,j.scale⟩)

axiom demand {M : Tests b} (P : Sampler M k) {l : ℕ} (old : Names b l) (js : List Stage) :
    MeasurePreserving (score old js 0) (law P l js)
      (Lax641446.PrimaryScoreLaw.demand (Lax641446.WidthThreshold.vertical M none) (Lax641446.DemandSlots.scales (stages js)))

axiom evaluated {M : Tests b} (P : Sampler M k) {l : ℕ} (old : Names b l) (js : List Stage) (w : Assignment b)
    (g : ℝ → ℝ) (mg : Measurable g) (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (∫ x, g (score old js 0 x w) ∂law P l js) = Lax641446.TruthSlots.stack (Lax641446.WidthThreshold.vertical M none)
      (Lax641446.DemandSlots.scales (stages js)) (fun B => g (B w)) 0

axiom locality {M : Tests b} {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ) (x : Sample M k l js) :
    ∃ (names : Names b (endSize k 0 js + endSize k l js)) (f : Cube (endSize k 0 js + endSize k l js) → ℝ),
      ∀ w, score old js t x w = f (restrictBits names w)

axiom bounds {M : Tests b} (P : Sampler M k) (l : ℕ) (js : List Stage) :
    IsProbabilityMeasure (law P l js) ∧ ∀ᵐ x ∂law P l js, ∀ (old : Names b l) (t : ℕ) (w : Assignment b),
      |score old js t x w| ≤ 2*(js.map (fun j => (j.count:ℝ)*|j.scale|)).sum

axiom displacement {M : Tests b} (P : Sampler M k) (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m)
    {l : ℕ} (old : Names b l) (js : List Stage) (fits : ∀ j ∈ js, j.count*j.scale^2*p*m ≤ 4) (t : ℕ) (w : Assignment b) :
    let d := fun x : Sample M k l js => score old js t x w-score old js 0 x w
    Integrable d (law P l js) ∧ (∫ x, |d x| ∂law P l js) ≤ ((js.take t).map (allocation p m)).sum

end
end Lax641446.FrozenScoreExperiment
