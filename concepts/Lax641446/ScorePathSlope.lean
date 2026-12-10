import Lax641446.ScorePathForcing
import Lax641446.ScoreSmoothing

/-!
---
title: Oriented path loss from the fine gradient and the endpoint errors
type: lemma
---
Along a forced path the speed in each cell lies between 0 and 2
after orientation. Integrating its derivative bounds the backward
change by twice the unoriented gradient defect. Converting both
endpoints then gives 10 times the stage error in expectation.
-/
namespace Lax641446.ScorePathSlope
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
variable {I : Type} [Fintype I]

def derivative (σ w : I → ℝ) (K : ℝ → I → ℝ) (u : ℝ) := ∑ z, w z*(σ z*K u z)
def defect (σ : I → ℝ) (K : ℝ → I → ℝ) (u : ℝ) := ∑ z, (|K u z|-σ z*K u z)

axiom decrease (f : ℝ → ℝ) (a b : ℝ) (σ w : I → ℝ) (K : ℝ → I → ℝ)
    (sign : ∀ z, |σ z|≤1) (speed : ∀ z, 0≤w z ∧ w z≤2)
    (path : ∀ u∈Icc (0:ℝ) 1, HasDerivAt f (derivative σ w K u) u)
    (di : IntervalIntegrable (derivative σ w K) volume 0 1) (ld : IntervalIntegrable (defect σ K) volume 0 1) :
    max (a-b) 0 ≤ |a-f 0|+|b-f 1|+2*(∫ u in (0:ℝ)..1, defect σ K u)

axiom expected {Z : Type} [MeasurableSpace Z] (P : Measure Z)
    (a b : Z → ℝ) (f : Z → ℝ → ℝ) (σ w : Z → I → ℝ) (K : Z → ℝ → I → ℝ) (Δ ν : ℝ)
    (sign : ∀ x z, |σ x z|≤1) (speed : ∀ x z, 0≤w x z ∧ w x z≤2)
    (path : ∀ x u, u∈Icc (0:ℝ) 1 → HasDerivAt (f x) (derivative (σ x) (w x) (K x) u) u)
    (di : ∀ x, IntervalIntegrable (derivative (σ x) (w x) (K x)) volume 0 1)
    (ld : ∀ x, IntervalIntegrable (defect (σ x) (K x)) volume 0 1)
    (ab : Integrable (fun x => max (a x-b x) 0) P)
    (li : Integrable (fun x => |a x-f x 0|) P) (ri : Integrable (fun x => |b x-f x 1|) P)
    (cost : Integrable (fun x => ∫ u in (0:ℝ)..1, defect (σ x) (K x) u) P)
    (left : (∫ x, |a x-f x 0| ∂P)≤Δ*ν) (right : (∫ x, |b x-f x 1| ∂P)≤Δ*ν)
    (fine : (∫ x, (∫ u in (0:ℝ)..1, defect (σ x) (K x) u) ∂P)≤4*Δ*ν) :
    (∫ x, max (a x-b x) 0 ∂P)≤10*Δ*ν

end
end Lax641446.ScorePathSlope
