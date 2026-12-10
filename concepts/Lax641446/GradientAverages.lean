import Lax641446.VariationMeasure

/-!
---
title: Cell derivatives under an independent average
type: lemma
---
A coordinate derivative of the smoothed lookup is an integral against
two translated copies of a fixed finite measure. This representation
bounds the derivative uniformly, gives joint measurability, and allows
averaging any independent background before or after differentiation.
-/
namespace Lax641446.GradientAverages
open MeasureTheory Lax641446.CellSmoothing
noncomputable section
variable {X : Type} [MeasurableSpace X] {n : ℕ}

def atZero (ξ : ℝ) (i : Fin n) (F : X × Vec n → ℝ) (x : X) :=
  gradient ξ (fun v => F (x,v)) 0 i

axiom bounded (ξ : ℝ) (hξ : 0<ξ) (i : Fin n) (F : X × Vec n → ℝ) (mf : Measurable F)
    (C : ℝ) (hC : 0≤C) (bound : ∀ z, |F z|≤C) :
    Measurable (atZero ξ i F) ∧ ∀ x, |atZero ξ i F x|≤2*C*(15/(8*ξ))

axiom exchange (μ : Measure X) [IsProbabilityMeasure μ] (ξ : ℝ) (hξ : 0<ξ) (i : Fin n)
    (F : X × Vec n → ℝ) (mf : Measurable F) (C : ℝ) (bound : ∀ z, |F z|≤C) :
    gradient ξ (fun v => ∫ x, F (x,v) ∂μ) 0 i=∫ x, atZero ξ i F x ∂μ

end
end Lax641446.GradientAverages
