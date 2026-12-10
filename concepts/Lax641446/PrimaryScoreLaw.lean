import Lax641446.TruthSlots
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
---
title: The primary demand measure on score functions
type: construction
---
Each slot adds its sampled predicate with an independent half-erased
amplitude. The resulting probability measure is supported on a bounded
set of scores. Integrating an observable of a truth value gives the
iterated slot expectation, including for locally bounded observables.
-/

namespace Lax641446.PrimaryScoreLaw

open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.DemandSlots Lax641446.TruthSlots MeasureTheory Set
noncomputable section

def pmf {α : Type} [Fintype α] (P : Law α) : PMF α :=
  PMF.ofFintype (fun i => ENNReal.ofReal (P.weight i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.nonnegative i), P.total, ENNReal.ofReal_one])

def amplitude : Measure ℝ :=
  ENNReal.ofReal (1/2) • Measure.dirac 0 +
  ENNReal.ofReal (1/4) • volume.restrict (Ioc (-1 : ℝ) 1)

theorem amplitudeMass : amplitude Set.univ = 1 := by
  simp only [amplitude, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  norm_num

def update {b : ℕ} (s : ℝ) (x : (Predicate b × ℝ) × Score b) : Score b :=
  fun w => x.2 w + s*x.1.2*indicator (x.1.1 w)

def demand {b : ℕ} (P : Law (Predicate b)) : List ℝ → Measure (Score b)
  | [] => Measure.dirac 0
  | s :: ss => (((pmf P).toMeasure.prod amplitude).prod (demand P ss)).map (update s)

def radius (ss : List ℝ) : ℝ := (ss.map abs).sum

axiom probability {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) :
    IsProbabilityMeasure (demand P ss) ∧ ∀ᵐ B ∂demand P ss, ∀ w, |B w| ≤ radius ss

axiom integrate {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ)
    (mF : Measurable F) (c : ℝ) (hF : ∀ B, |F B| ≤ c) (B : Score b) :
    (∫ Y, F (B+Y) ∂demand P ss) = stack P ss F B

axiom expectation {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (w : Assignment b)
    (g : ℝ → ℝ) (mg : Measurable g) (bounded : BoundedOnIntervals g) :
    (∫ Y, g (Y w) ∂demand P ss) = stack P ss (fun B => g (B w)) 0

end
end Lax641446.PrimaryScoreLaw
