import Lax641446.CommonDraws
import Lax641446Proofs.FiniteLaws
import Lax641446Proofs.ConditionalHistory

namespace Lax641446Proofs.CommonDraws
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.FiniteLaws
open scoped Classical
noncomputable section
open Lax641446.CommonDraws
set_option backward.isDefEq.respectTransparency false

variable {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']
variable {μ : Measure X} {ν : Measure Y} {R : X → Y → Prop}
  {μ' : Measure X'} {ν' : Measure Y'} {R' : X' → Y' → Prop}

theorem finite (h : Coupled μ ν R) : IsFiniteMeasure μ ∧ IsFiniteMeasure ν := by
  obtain ⟨Ω,_,ρ,_,f,g,hf,hg,_⟩ := h
  rw [←hf.map_eq,←hg.map_eq]
  exact ⟨inferInstance,inferInstance⟩

theorem identical (μ : Measure X) [IsFiniteMeasure μ] : Coupled μ μ Eq :=
  ⟨X,_,μ,inferInstance,id,id,.id _,.id _,fun _ => rfl⟩

theorem weaken (h : Coupled μ ν R) {S : X → Y → Prop} (r : ∀ x y, R x y → S x y) :
    Coupled μ ν S := by
  obtain ⟨Ω,_,ρ,_,f,g,hf,hg,hr⟩ := h
  exact ⟨Ω,_,ρ,inferInstance,f,g,hf,hg,fun z => r _ _ (hr z)⟩

theorem map (h : Coupled μ ν R) {f : X → X'} {g : Y → Y'} (mf : Measurable f) (mg : Measurable g)
    (r : ∀ x y, R x y → R' (f x) (g y)) : Coupled (μ.map f) (ν.map g) R' := by
  obtain ⟨Ω,_,ρ,_,u,v,hu,hv,hr⟩ := h
  exact ⟨Ω,_,ρ,inferInstance,_,_,(show MeasurePreserving f μ (μ.map f) from ⟨mf,rfl⟩).comp hu,
    (show MeasurePreserving g ν (ν.map g) from ⟨mg,rfl⟩).comp hv,fun z => r _ _ (hr z)⟩

/--
---
conclusion: Lax641446.CommonDraws.pair
---
Take the independent product of the two common spaces. Both
coordinate projections preserve their prescribed product measures.
-/
theorem pair (h : Coupled μ ν R) (h' : Coupled μ' ν' R') :
    Coupled (μ.prod μ') (ν.prod ν') (fun p q => R p.1 q.1 ∧ R' p.2 q.2) := by
  obtain ⟨_,_⟩ := finite h
  obtain ⟨_,_⟩ := finite h'
  obtain ⟨Ω,_,ρ,_,f,g,hf,hg,hr⟩ := h
  obtain ⟨Ω',_,ρ',_,f',g',hf',hg',hr'⟩ := h'
  exact ⟨Ω × Ω',_,ρ.prod ρ',inferInstance,_,_,hf.prod hf',hg.prod hg',fun z => ⟨hr z.1,hr' z.2⟩⟩

/--
---
conclusion: Lax641446.CommonDraws.array
---
Choose a common space for each coordinate. The product of the
coordinate maps preserves the full batch laws.
-/
theorem array {I : Type} [Fintype I] {u : I → Measure X} {v : I → Measure Y}
    (h : ∀ i, Coupled (u i) (v i) R) :
    Coupled (Measure.pi u) (Measure.pi v) (fun p q => ∀ i, R (p i) (q i)) := by
  have hu : ∀ i, IsFiniteMeasure (u i) := fun i => (finite (h i)).1
  have hv : ∀ i, IsFiniteMeasure (v i) := fun i => (finite (h i)).2
  unfold Coupled at h
  choose Ω m ρ hρ rest using h
  choose f g hf hg hr using rest
  exact ⟨∀ i, Ω i,_,Measure.pi ρ,inferInstance,_,_,measurePreserving_pi ρ u hf,
    measurePreserving_pi ρ v hg,fun z i => hr i (z i)⟩

/--
---
conclusion: Lax641446.CommonDraws.expectation
---
Pull each integral back along its projection. The two integrands
are pointwise equal on the common space.
-/
theorem expectation (h : Coupled μ ν R) (f : X → ℝ) (g : Y → ℝ)
    (mf : Measurable f) (mg : Measurable g) (eq : ∀ x y, R x y → f x=g y) :
    (∫ x, f x ∂μ) = ∫ y, g y ∂ν := by
  obtain ⟨Ω,_,ρ,_,u,v,hu,hv,hr⟩ := h
  rw [←hu.map_eq,←hv.map_eq,integral_map hu.measurable.aemeasurable mf.aestronglyMeasurable,
    integral_map hv.measurable.aemeasurable mg.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun z => eq _ _ (hr z)))

end
end Lax641446Proofs.CommonDraws
