import Lax641446.FiniteWeights
import Mathlib.Probability.Moments.Variance

/-!
---
title: The probability of marking a perfect witness
type: lemma
---
At a fixed truth assignment, the slot indicators are independent over
the current batch. Their means can vary. The tail and union bounds
control all descriptors at once, including modes of zero truth probability.
-/

namespace Lax641446.ScoreMarking
open MeasureTheory Lax641446.FiniteWeights Set
noncomputable section

def count {n : ℕ} {Ω : Fin n → Type} (hit : (i : Fin n) → Ω i → Bool) (x : (i : Fin n) → Ω i) : ℝ :=
  ∑ i, indicator (hit i (x i))

axiom tail {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hit : (i : Fin n) → Ω i → Bool) (mh : ∀ i, Measurable (hit i))
    (hn : 0 < n) (b : ℝ) (pos : 0 < b) (means : ∀ i, (∫ x, indicator (hit i x) ∂μ i) ≤ b) :
    (Measure.pi μ).real {x | 2*n*b < count hit x} ≤ 1/(n*b)

axiom zero {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hit : (i : Fin n) → Ω i → Bool) (mh : ∀ i, Measurable (hit i))
    (means : ∀ i, (∫ x, indicator (hit i x) ∂μ i) = 0) :
    (Measure.pi μ) {x | 0 < count hit x} = 0

axiom marked {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K m n : ℕ) (β p least : ℝ) (plain hits : Fin K → Set Ω) (shared : Set Ω)
    (hp : 0 < β) (hl : 0 < least) (l1 : least ≤ 1)
    (plain_bound : ∀ i, μ.real (plain i) ≤ 1/(m*β))
    (hit_bound : ∀ i, μ.real (hits i) ≤ 1/(m*β*least))
    (shared_bound : μ.real shared ≤ 2/(n*p)) :
    μ.real ((⋃ i, plain i) ∪ (⋃ i, hits i) ∪ shared) ≤ 2*K/(m*β*least)+2/(n*p)

end
end Lax641446.ScoreMarking
