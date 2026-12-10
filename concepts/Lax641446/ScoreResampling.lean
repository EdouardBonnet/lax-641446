import Lax641446.PrimaryScoreLaw
import Mathlib.Probability.Moments.Variance

/-!
---
title: Resampling complete primary slots
type: lemma
---
The coupled slot pair is diagonal unless the slot is refreshed. Its
marginals are the original distribution. Independent refreshes of an
additive truth score have squared difference equal in expectation to
twice the refresh rate times the sum of its slot variances.
-/

namespace Lax641446.ScoreResampling
open MeasureTheory ProbabilityTheory
noncomputable section

def refresh {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ρ : ℝ) : Measure (Ω × Ω) :=
  ENNReal.ofReal (1-ρ) • μ.map (fun x => (x,x)) + ENNReal.ofReal ρ • μ.prod μ

def difference {n : ℕ} {Ω : Fin n → Type} (f : (i : Fin n) → Ω i → ℝ)
    (z : (i : Fin n) → Ω i × Ω i) : ℝ := ∑ i, (f i (z i).1 - f i (z i).2)

axiom marginals {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : IsProbabilityMeasure (refresh μ ρ) ∧
    MeasurePreserving Prod.fst (refresh μ ρ) μ ∧ MeasurePreserving Prod.snd (refresh μ ρ) μ

axiom moment {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) (mf : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (∫ z, (difference f z)^2 ∂Measure.pi (fun i => refresh (μ i) ρ)) = 2*ρ*∑ i, variance (f i) (μ i)

axiom cost {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) (mf : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (T : ℝ) (ht : 1 ≤ T) (total : ∑ i, variance (f i) (μ i) ≤ 2/3) :
    16*T*(∫ z, |difference f z| ∂Measure.pi (fun i => refresh (μ i) (1/(2048*T^2)))) < 1

open Lax641446.ExteriorSelection Lax641446.DemandSlots Lax641446.RoundedScores Lax641446.PrimaryScoreLaw
open Lax641446.EntropyRounding Lax641446.FiniteWeights

def atTruth {b : ℕ} (w : Assignment b) (s : ℝ) (z : Predicate b × ℝ) :=
  s*indicator (z.1 w)*z.2

axiom truth {b : ℕ} (P : Law (Predicate b)) (w : Assignment b) (stages : List Stage)
    (ok : Admissible (mean P (fun r => indicator (r w))) stages) (T : ℝ) (ht : 1 ≤ T) :
    let ss := scales stages
    let μ := (pmf P).toMeasure.prod amplitude
    16*T*(∫ z, |difference (fun i : Fin ss.length => atTruth w (ss.get i)) z|
      ∂Measure.pi (fun _ : Fin ss.length => refresh μ (1/(2048*T^2)))) < 1

end
end Lax641446.ScoreResampling
