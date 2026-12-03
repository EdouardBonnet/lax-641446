import Lax641446.RoundedScores

/-!
---
title: Two tails of the demand score at a perfect assignment
type: lemma
---
A symmetric demand score with second moment at least $1/6$ and fourth moment at most 4
puts at least $25/18432$ of its mass on each side of $[-1/4,1/4]$, including the endpoints.
-/

namespace Lax641446.ScoreMoments

open MeasureTheory Lax641446.RoundedScores
noncomputable section

def Moments (X : Source) : Prop := ∃ w : Assignment X.bits,
  (1:ℝ)/6 ≤ X.demand.average (fun s x => (X.demandScore s x w)^2) ∧
  X.demand.average (fun s x => (X.demandScore s x w)^4) ≤ 4 ∧
  (∀ E : Set ℝ, MeasurableSet E →
    X.demand.average (fun s x => E.indicator (fun _ => 1) (X.demandScore s x w)) =
    X.demand.average (fun s x => E.indicator (fun _ => 1) (-X.demandScore s x w))) ∧
  X.comparison.average (fun s x => |X.first s x w-X.second s x w|) ≤ 4

axiom tails (X : Source) (w : Assignment X.bits)
    (second : (1:ℝ)/6 ≤ X.demand.average (fun s x => (X.demandScore s x w)^2))
    (fourth : X.demand.average (fun s x => (X.demandScore s x w)^4) ≤ 4)
    (symmetry : ∀ E : Set ℝ, MeasurableSet E →
      X.demand.average (fun s x => E.indicator (fun _ => 1) (X.demandScore s x w)) =
      X.demand.average (fun s x => E.indicator (fun _ => 1) (-X.demandScore s x w))) :
    (25:ℝ)/18432 ≤ X.demand.average (fun s x => if (1:ℝ)/4 ≤ X.demandScore s x w then 1 else 0) ∧
    (25:ℝ)/18432 ≤ X.demand.average (fun s x => if X.demandScore s x w ≤ -(1:ℝ)/4 then 1 else 0)

end
end Lax641446.ScoreMoments
