import Lax641446.ScorePathEndpoints
import Lax641446.ScorePathMenu
import Mathlib.MeasureTheory.Integral.Pi

/-!
---
title: The common deleted-slot probability law
type: construction
---
Conditional on a fixed exterior, the earlier trial data and the current
independent slots have a product distribution. Deleting any slot leaves
the same background law independent of the entire deleted draw. Adding
an orientation determined outside the tested subbatch preserves this
factorization. Forgetting it recovers the ordinary background law.
-/
namespace Lax641446.DeletedBackgrounds
open Lax641446.RoundedScores MeasureTheory
noncomputable section
variable {X Y D : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace D] {b : ℕ}

def draws (n : ℕ) (ρ : Measure Y) := Measure.pi (fun _ : Fin n => ρ)
def score (B : X → Score b) (V : X → Y → Score b) {n : ℕ} (x : X) (y : Fin n → Y) :=
  B x + ∑ i, V x (y i)
def remaining (B : X → Score b) (V : X → Y → Score b) {n : ℕ} (i : Fin (n+1)) (x : X)
    (y : Fin (n+1) → Y) := score B V x (fun k => y (i.succAbove k))
def observe (B : X → Score b) (V : X → Y → Score b) (C : X → D) {n : ℕ} (z : X × (Fin n → Y)) :=
  (score B V z.1 z.2,C z.1)
def kernel (n : ℕ) (μ : Measure X) (ρ : Measure Y) (B : X → Score b) (V : X → Y → Score b)
    (C : X → D) := (μ.prod (draws n ρ)).map (observe B V C)

axiom independent (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (B : X → Score b) (V : X → Y → Score b) (C : X → D) (mB : Measurable B)
    (mV : Measurable (Function.uncurry V)) (mC : Measurable C) (i : Fin (n+1)) :
    MeasurePreserving (fun z : X × (Fin (n+1) → Y) => ((remaining B V i z.1 z.2,C z.1),z.2 i))
      (μ.prod (draws (n+1) ρ)) ((kernel n μ ρ B V C).prod ρ)

variable {E : Type} [MeasurableSpace E]
def extended (n r : ℕ) (μ : Measure X) (ρ : Measure Y) (B : X → Score b) (V : X → Y → Score b)
    (C : X → D) (sign : X → Score b → E) :=
  kernel n (μ.prod (draws r ρ)) ρ (fun z => score B V z.1 z.2) (fun z y => V z.1 y)
    (fun z => (C z.1,sign z.1 (score B V z.1 z.2)))

axiom subbatch (n r : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (B : X → Score b) (V : X → Y → Score b) (C : X → D) (sign : X → Score b → E)
    (mB : Measurable B) (mV : Measurable (Function.uncurry V)) (mC : Measurable C)
    (ms : Measurable (Function.uncurry sign)) (i : Fin (n+1)) :
    MeasurePreserving (fun z : (X × (Fin r → Y)) × (Fin (n+1) → Y) =>
      let A := score B V z.1.1 z.1.2
      ((A + ∑ k, V z.1.1 (z.2 (i.succAbove k)),C z.1.1,sign z.1.1 A),z.2 i))
      (((μ.prod (draws r ρ)).prod (draws (n+1) ρ))) ((extended n r μ ρ B V C sign).prod ρ) ∧
    MeasurePreserving (fun z : Score b × D × E => (z.1,z.2.1)) (extended n r μ ρ B V C sign)
      (kernel (r+n) μ ρ B V C)

def translate (s a : ℝ) (r : Lax641446.ExteriorSelection.Predicate b) (B : Score b) : Score b :=
  fun w => B w+s*a*Lax641446.FiniteWeights.indicator (r w)

def centered (amps : Measure ℝ) (φ : D → Score b → ℝ) (s : ℝ)
    (r : Lax641446.ExteriorSelection.Predicate b) (a : ℝ) (z : Score b × D) :=
  (φ z.2 (translate s a r z.1)-(∫ t, φ z.2 (translate s t r z.1) ∂amps))/s

axiom response (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (B : X → Score b) (V : X → Y → Score b) (C : X → D) (mB : Measurable B)
    (mV : Measurable (Function.uncurry V)) (mC : Measurable C) (amps : Measure ℝ) [IsProbabilityMeasure amps]
    (φ : D → Score b → ℝ) (mφ : Measurable (Function.uncurry φ)) (s : ℝ)
    (i : Fin (n+1)) (r : Lax641446.ExteriorSelection.Predicate b) (a : ℝ) :
    (∫ z : X × (Fin (n+1) → Y), centered amps φ s r a (remaining B V i z.1 z.2,C z.1)
      ∂μ.prod (draws (n+1) ρ)) = ∫ z, centered amps φ s r a z ∂kernel n μ ρ B V C ∧
    (∀ z, centered amps φ s (fun _ => false) a z = 0)

end
end Lax641446.DeletedBackgrounds
