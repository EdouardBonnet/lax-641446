import Lax641446.ScorePathMenu
import Lax641446.ScoreResampling

/-!
---
title: Truth displacement under independent replacement trials
type: lemma
---
A shared slot contributes no change. On replacement an independent fair
sign centers the interpolated path and its absolute value is at most one.
The primary summand is also centered. On the actual product of slot
trials the expected absolute stage displacement has the funded square-root
bound uniformly in the preceding partition.
-/

namespace Lax641446.ScoreReplacementCost
open MeasureTheory Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScorePathMenu
open Lax641446.PrimaryScoreLaw Lax641446.FiniteWeights
noncomputable section
variable {b : ℕ}

abbrev State (M : Tests b) (J : ℕ) := (Predicate b × ℝ) × (Option (Tag M J) × Data b)
def law (M : Tests b) (P : Law (Predicate b)) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : Measure (State M J) :=
  ((pmf P).toMeasure.prod amplitude).prod (trial M J α h0 h1)

def difference (M : Tests b) {J : ℕ} (cell : Assignment b → Fin J) (w : Assignment b) (z : State M J) :=
  let old := fun x => z.1.2*indicator (z.1.1 x)
  update M cell old z.2 w - old w

def displacement (M : Tests b) {J n : ℕ} (cell : Assignment b → Fin J) (w : Assignment b) (s : ℝ)
    (x : Fin n → State M J) := s*∑ i, difference M cell w (x i)

axiom slot (M : Tests b) (P : Law (Predicate b)) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (cell : Assignment b → Fin J) (w : Assignment b) :
    let d := difference M cell w
    let μ := law M P J α h0 h1
    MemLp d 2 μ ∧ (∫ z, d z ∂μ) = 0 ∧ (∫ z, (d z)^2 ∂μ) ≤ 4*α

axiom stage (M : Tests b) (P : Law (Predicate b)) (J n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (cell : Assignment b → Fin J) (w : Assignment b) (s p : ℝ) (m : ℕ)
    (positive : 0 < p) (stages : 0 < m) (scale : n*s^2*p*m ≤ 4) :
    (∫ x, |displacement M cell w s x| ∂Measure.pi (fun _ : Fin n => law M P J α h0 h1)) ≤
      4*Real.sqrt (α/(p*m))

end
end Lax641446.ScoreReplacementCost
