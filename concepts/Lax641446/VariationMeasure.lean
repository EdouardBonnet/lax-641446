import Lax641446.CellSmoothing

/-!
---
title: Finite measures for the gradient comparison coordinates
type: construction
---
The projected gradient uses the absolute derivative of the quartic
density on its full interval. The variation comparison uses the
positive half of that measure. Its two endpoints differ by twice the
drawn coordinate and have total mean displacement one.
-/
namespace Lax641446.VariationMeasure
open MeasureTheory Set Lax641446.ScoreSmoothing
open scoped ENNReal
noncomputable section

def slopeLaw (lo hi ξ : ℝ) := (volume.restrict (Ioc lo hi)).withDensity (fun t => ENNReal.ofReal |densitySlope ξ t|)
def full (ξ : ℝ) := slopeLaw (-ξ) ξ ξ
def half (ξ : ℝ) := slopeLaw 0 ξ ξ

axiom integrate (lo hi ξ : ℝ) (le : lo≤hi) (g : ℝ → ℝ) :
    (∫ t, g t ∂slopeLaw lo hi ξ) = ∫ t in lo..hi, |densitySlope ξ t| * g t

axiom full_law (ξ : ℝ) (h : 0<ξ) :
    IsFiniteMeasure (full ξ) ∧ (∀ᵐ t ∂full ξ, |t|≤ξ) ∧ (full ξ).real univ=15/(8*ξ)

axiom half_law (ξ : ℝ) (h : 0<ξ) :
    IsFiniteMeasure (half ξ) ∧ (∀ᵐ t ∂half ξ, 0≤t ∧ t≤ξ) ∧
    (half ξ).real univ≤15/(8*ξ) ∧ (∫ t, 2*t ∂half ξ)=1

axiom slice {n : ℕ} (ξ : ℝ) (h : 0<ξ) (i : Fin (n+1)) (F : Lax641446.CellSmoothing.Vec (n+1) → ℝ)
    (mf : Measurable F) (C : ℝ) (bound : ∀ v, |F v|≤C) :
    Lax641446.CellSmoothing.raw ξ i 0 F =
    ∫ z : ℝ × Lax641446.CellSmoothing.Vec n, |F (i.insertNth z.1 z.2)-F (i.insertNth (-z.1) z.2)|
      ∂(half ξ).prod (Lax641446.CellSmoothing.law n ξ)

axiom signed_slice {n : ℕ} (ξ : ℝ) (h : 0<ξ) (i : Fin (n+1)) (F : Lax641446.CellSmoothing.Vec (n+1) → ℝ)
    (mf : Measurable F) (C : ℝ) (bound : ∀ v, |F v|≤C) :
    Lax641446.CellSmoothing.gradient ξ F 0 i =
    ∫ z : ℝ × Lax641446.CellSmoothing.Vec n, F (i.insertNth z.1 z.2)-F (i.insertNth (-z.1) z.2)
      ∂(half ξ).prod (Lax641446.CellSmoothing.law n ξ)

end
end Lax641446.VariationMeasure
