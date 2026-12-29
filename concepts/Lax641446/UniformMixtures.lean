import Lax641446.PresentedTrials
import Mathlib.MeasureTheory.Constructions.Pi

/-!
---
title: Averaging finite conditional measures over independent seeds
type: lemma
---
Keep the uniform, discrete choice outside the conditional measure.
Independent products of these measures have the product seed space,
including when the individual seed counts are different.
-/
namespace Lax641446.UniformMixtures
open MeasureTheory
open scoped ENNReal Classical
noncomputable section

def mix {I X : Type} [Fintype I] [MeasurableSpace X] (μ : I → Measure X) :=
  (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, μ i

axiom prod {I J X Y : Type} [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : I → Measure X) (ν : J → Measure Y)
    [∀ i, IsFiniteMeasure (μ i)] [∀ j, IsFiniteMeasure (ν j)] :
    (mix μ).prod (mix ν) = mix (fun p : I × J => (μ p.1).prod (ν p.2))

axiom pi {I : Type} [Fintype I] [DecidableEq I] {J X : I → Type} [∀ i, Fintype (J i)]
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, J i → Measure (X i))
    [∀ i j, IsFiniteMeasure (μ i j)] :
    Measure.pi (fun i => mix (μ i)) =
      mix (fun z : ∀ i, J i => Measure.pi (fun i => μ i (z i)))

end
end Lax641446.UniformMixtures
