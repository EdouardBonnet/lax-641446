import Lax641446.FiniteLaws
import Lax641446.ConditionalHistory

/-!
---
title: Coupling independent inputs and passing to comparison integrals
type: theorem
---
Use a common finite measure and two measure-preserving maps. The
relation holds for every point of the common space. This allows
arbitrary finite products, including batches with no trials.
-/
namespace Lax641446.CommonDraws
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.FiniteLaws
open scoped Classical
noncomputable section

variable {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

def Coupled (μ : Measure X) (ν : Measure Y) (R : X → Y → Prop) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω), IsFiniteMeasure ρ ∧
    ∃ (f : Ω → X) (g : Ω → Y), MeasurePreserving f ρ μ ∧ MeasurePreserving g ρ ν ∧
      ∀ z, R (f z) (g z)

variable {μ : Measure X} {ν : Measure Y} {R : X → Y → Prop}
  {μ' : Measure X'} {ν' : Measure Y'} {R' : X' → Y' → Prop}

axiom pair (h : Coupled μ ν R) (h' : Coupled μ' ν' R') :
    Coupled (μ.prod μ') (ν.prod ν') (fun p q => R p.1 q.1 ∧ R' p.2 q.2)

axiom array {I : Type} [Fintype I] {u : I → Measure X} {v : I → Measure Y}
    (h : ∀ i, Coupled (u i) (v i) R) :
    Coupled (Measure.pi u) (Measure.pi v) (fun p q => ∀ i, R (p i) (q i))

axiom expectation (h : Coupled μ ν R) (f : X → ℝ) (g : Y → ℝ)
    (mf : Measurable f) (mg : Measurable g) (eq : ∀ x y, R x y → f x=g y) :
    (∫ x, f x ∂μ) = ∫ y, g y ∂ν

end
end Lax641446.CommonDraws
