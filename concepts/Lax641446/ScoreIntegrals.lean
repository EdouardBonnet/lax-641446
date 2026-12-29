import Lax641446.CommonMenu

/-!
---
title: Finite sums of weighted score integrals under conditioning
type: theorem
---
Conditioning commutes with restriction to a marked event, adjoining
independent numerical variables, summing over formal coordinates and
multiplying by the fixed comparison weights.
-/
namespace Lax641446.ScoreIntegrals
open MeasureTheory Lax641446.RoundedScores Lax641446.FiniteLaws
open Lax641446.UniformMixtures Lax641446.CommonDraws Lax641446.ScoreKeys
open scoped ENNReal Classical
noncomputable section

abbrev Cost (b : ℕ) := (Score b → Score b → ℝ) → ℝ

variable {b : ℕ} {X : Type} [MeasurableSpace X]

def Realized (K : Cost b) :=
  ∃ μ : Measure (Score b × Score b), IsFiniteMeasure μ ∧ ∀ g, Test g → K g=∫ p, g p.1 p.2 ∂μ

structure Splits {I : Type} [Fintype I] (K : Cost b) (D : I → Cost b) : Prop where
  finite : ∀ i, Realized (D i)
  eq : ∀ g, Test g → K g=∑ i, (1/(Fintype.card I:ℝ))*D i g

def value (μ : Measure X) (f : Bool → X → Score b) : Cost b :=
  fun g => ∫ x, g (f false x) (f true x) ∂μ

axiom condition {I : Type} [Fintype I] (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (f : Bool → X → Score b) (mf : ∀ s, Measurable (f s)) :
    Splits (value (mix μ) f) (fun i => value (μ i) f)

axiom scale {I : Type} [Fintype I] {K : Cost b} {D : I → Cost b} (h : Splits K D)
    (a : ℝ) (ha : 0≤a) : Splits (fun g => a*K g) (fun i g => a*D i g)

axiom sum {I J : Type} [Fintype I] [Fintype J] (K : J → Cost b) (D : J → I → Cost b)
    (h : ∀ j, Splits (K j) (D j)) :
    Splits (fun g => ∑ j, K j g) (fun i g => ∑ j, D j i g)

axiom restrict {Y : Type} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {R : X → Y → Prop} (h : Coupled μ ν R) (A : Set X) (B : Set Y)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (eq : ∀ x y, R x y → (x∈A ↔ y∈B)) :
    Coupled (μ.restrict A) (ν.restrict B) R

end
end Lax641446.ScoreIntegrals
