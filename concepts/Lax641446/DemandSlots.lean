import Lax641446.ScoreMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
---
title: Independent slots of the demand score
type: lemma
---
At a perfect assignment a conjunction is true with probability $p$. Independently, its
amplitude is zero with probability $1/2$ and otherwise uniform on $[-1,1]$. Iterating
this single-slot law gives the law of the demand score at that assignment.
-/

namespace Lax641446.DemandSlots

open Lax641446.RoundedScores MeasureTheory
noncomputable section

/-- Add one independent slot to the partial sum at $x$. -/
def step (p s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1-p/2)*f x + (p/4)*(∫ u in (-1:ℝ)..1, f (x+s*u))

def average (p : ℝ) : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | s :: rest, f, x => step p s (average p rest f) x

def variance (p : ℝ) (scales : List ℝ) : ℝ :=
  (scales.map (fun s => p*s^2/6)).sum

structure Stage where
  size : ℕ
  scale : ℝ

def scales (stages : List Stage) : List ℝ :=
  stages.flatMap (fun j => List.replicate j.size j.scale)

/-- Squared scale bounds of Section 6, together with the bound on each summand. -/
def Admissible (p : ℝ) (stages : List Stage) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 < stages.length ∧ ∀ j ∈ stages,
    |j.scale| ≤ 1 ∧ 1 ≤ p*j.scale^2*stages.length*j.size ∧
    p*j.scale^2*stages.length*j.size ≤ 4

def BoundedOnIntervals (f : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x, |x| ≤ R → |f x| ≤ B

/-- The evaluated demand has the independent slot law. The second term concerns the
comparison experiments at the same truth assignment. -/
def AtWitness (X : Source) : Prop := ∃ (w : Assignment X.bits) (p : ℝ) (stages : List Stage),
  Admissible p stages ∧
  (∀ f : ℝ → ℝ, Measurable f → BoundedOnIntervals f →
    X.demand.average (fun s x => f (X.demandScore s x w)) = average p (scales stages) f 0) ∧
  X.comparison.average (fun s x => |X.first s x w-X.second s x w|) ≤ 4

axiom moments (X : Source) (yes : AtWitness X) : Lax641446.ScoreMoments.Moments X

end
end Lax641446.DemandSlots
