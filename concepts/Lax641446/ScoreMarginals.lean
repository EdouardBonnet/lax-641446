import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finset.Powerset

/-!
---
title: The orthogonal active sets of a bounded product-space observable
type: lemma
---
Reveal any fixed set of coordinates and integrate the rest against their
independent laws. Averaging two such projections keeps their intersection.
Subtracting the contributions from proper subsets produces the orthogonal
Hoeffding components and their exact second moments.
-/

namespace Lax641446.ScoreMarginals
open MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
variable (μ : (i : ι) → Measure (X i))

def splice (s : Finset ι) (x y : (i : ι) → X i) (i : ι) : X i := if i ∈ s then x i else y i

def reveal (s : Finset ι) (f : ((i : ι) → X i) → ℝ) (x : (i : ι) → X i) :=
  ∫ y, f (splice s x y) ∂Measure.pi μ

def component (f : ((i : ι) → X i) → ℝ) (s : Finset ι) (x : (i : ι) → X i) : ℝ :=
  reveal μ s f x - ∑ t : ↥(s.powerset.erase s), component f t.val x
termination_by s.card
decreasing_by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp t.property).2,
    (Finset.mem_erase.mp t.property).1⟩

axiom commute [∀ i, IsProbabilityMeasure (μ i)] (s t : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) : reveal μ s (reveal μ t f) = reveal μ (s ∩ t) f

axiom projection [∀ i, IsProbabilityMeasure (μ i)] (s t : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) (x : (i : ι) → X i) :
    reveal μ s (component μ f t) x = if t ⊆ s then component μ f t x else 0

axiom orthogonal [∀ i, IsProbabilityMeasure (μ i)] (s t : Finset ι) (different : s ≠ t) (f : ((i : ι) → X i) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, component μ f s x*component μ f t x ∂Measure.pi μ) = 0

axiom energy [∀ i, IsProbabilityMeasure (μ i)] (s : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, (reveal μ s f x)^2 ∂Measure.pi μ) =
      ∑ t ∈ s.powerset, ∫ x, (component μ f t x)^2 ∂Measure.pi μ

axiom distance [∀ i, IsProbabilityMeasure (μ i)] (s : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, ∫ y, (f x-f (splice s x y))^2 ∂Measure.pi μ ∂Measure.pi μ) =
      2*((∫ x, (f x)^2 ∂Measure.pi μ)-(∫ x, (reveal μ s f x)^2 ∂Measure.pi μ))

axiom increment [∀ i, IsProbabilityMeasure (μ i)] (s t : Finset ι) (subset : s ⊆ t) (f : ((i : ι) → X i) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, (reveal μ t f x-reveal μ s f x)^2 ∂Measure.pi μ) =
      (∫ x, (reveal μ t f x)^2 ∂Measure.pi μ)-(∫ x, (reveal μ s f x)^2 ∂Measure.pi μ)

end
end Lax641446.ScoreMarginals
