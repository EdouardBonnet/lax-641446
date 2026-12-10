import Lax641446.ScoreMarginals
import Lax641446.PrefixLaws

/-!
---
title: The spectrum of whole-slot resampling
type: lemma
---
A single resampling coin can govern several independent coordinates
in a complete slot. The probability of retaining an active set counts
the distinct slots it visits. The squared noise distance therefore
bounds the mass on components meeting many slots.
-/

namespace Lax641446.ScoreNoiseSpectrum
open MeasureTheory Lax641446.ScoreMarginals Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.EntropyRounding
noncomputable section

def coin (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : Law Bool where
  weight b := if b then 1-ρ else ρ
  nonnegative b := by cases b <;> simp [h0,h1]
  total := by simp

def maskLaw (n : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) := sampled (fun _ : Fin n => coin ρ h0 h1)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
variable (μ : (i : ι) → Measure (X i)) {n : ℕ}

def retained (slot : ι → Fin n) (m : Fin n → Bool) : Finset ι := Finset.univ.filter (fun i => m (slot i))

def mass (f : ((i : ι) → X i) → ℝ) (s : Finset ι) := ∫ x, (component μ f s x)^2 ∂Measure.pi μ

def noise (slot : ι → Fin n) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : ((i : ι) → X i) → ℝ) :=
  mean (maskLaw n ρ h0 h1) (fun m => ∫ x, ∫ y, (f x-f (splice (retained slot m) x y))^2 ∂Measure.pi μ ∂Measure.pi μ)

axiom spectrum [∀ i, IsProbabilityMeasure (μ i)] (slot : ι → Fin n) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (f : ((i : ι) → X i) → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    noise μ slot ρ h0 h1 f = 2*∑ s : Finset ι, (1-(1-ρ)^(s.image slot).card)*mass μ f s

axiom tail [∀ i, IsProbabilityMeasure (μ i)] (slot : ι → Fin n) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (k : ℕ) (large : 1 ≤ k*ρ) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∑ s : Finset ι with k < (s.image slot).card, mass μ f s) ≤ noise μ slot ρ h0 h1 f

end
end Lax641446.ScoreNoiseSpectrum
