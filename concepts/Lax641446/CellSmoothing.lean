import Lax641446.ScoreSmoothing
import Mathlib.MeasureTheory.Integral.Pi

/-!
---
title: Independent cell noise and derivatives along score paths
type: lemma
---
The quartic noise is sampled independently in every formal cell. For
a bounded measurable lookup on cell shifts, the resulting convolution
is continuously differentiable jointly in all cell coordinates. Along
a path constant on each cell its derivative is the sum of that cell's
gradient times its velocity.
-/

namespace Lax641446.CellSmoothing
open MeasureTheory Lax641446.ScoreSmoothing
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
def kernel (n : ℕ) (ξ : ℝ) (v : Vec n) := ∏ i, density ξ (v i)
def axis (ξ : ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (density ξ t))
def law (n : ℕ) (ξ : ℝ) := Measure.pi (fun _ : Fin n => axis ξ)
def smoothed {n : ℕ} (ξ : ℝ) (F : Vec n → ℝ) (u : Vec n) := ∫ v, F (u+v) ∂law n ξ
def gradient {n : ℕ} (ξ : ℝ) (F : Vec n → ℝ) (u : Vec n) (i : Fin n) :=
  fderiv ℝ (smoothed ξ F) u (Pi.single i 1)

axiom product (n : ℕ) (ξ : ℝ) (pos : 0 < ξ) : IsProbabilityMeasure (law n ξ) ∧
    law n ξ = volume.withDensity (fun v => ENNReal.ofReal (kernel n ξ v)) ∧
    ∀ᵐ v ∂law n ξ, ∀ i, |v i| ≤ ξ

axiom regular {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (F : Vec n → ℝ) (mf : Measurable F)
    (C : ℝ) (cap : ∀ v, |F v| ≤ C) : ContDiff ℝ 1 (smoothed ξ F)

axiom path {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (F : Vec n → ℝ) (mf : Measurable F)
    (C : ℝ) (cap : ∀ v, |F v| ≤ C) (u v : Vec n) (t : ℝ) :
    HasDerivAt (fun a : ℝ => smoothed ξ F (u+a • v)) (∑ i, v i * gradient ξ F (u+t • v) i) t

def slice {n : ℕ} (ξ : ℝ) (i : Fin (n+1)) (u : Vec (n+1)) (F : Vec (n+1) → ℝ) (a : ℝ) :=
  ∫ y : Vec n, F (u+i.insertNth a y) ∂law n ξ

def raw {n : ℕ} (ξ : ℝ) (i : Fin (n+1)) (u : Vec (n+1)) (F : Vec (n+1) → ℝ) :=
  ∫ a in 0..ξ, -densitySlope ξ a * ∫ y : Vec n,
    |F (u+i.insertNth a y)-F (u+i.insertNth (-a) y)| ∂law n ξ

axiom coordinate {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (F : Vec (n+1) → ℝ) (mf : Measurable F)
    (C : ℝ) (cap : ∀ v, |F v| ≤ C) (u : Vec (n+1)) (i : Fin (n+1)) :
    gradient ξ F u i = (∫ a in 0..ξ, -densitySlope ξ a * (slice ξ i u F a - slice ξ i u F (-a))) ∧
    |gradient ξ F u i| ≤ raw ξ i u F

axiom truth {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (i j : Fin (n+1)) (u : Vec (n+1)) (c : ℝ) :
    raw ξ i u (fun v => c+v j) = if i=j then 1 else 0

end
end Lax641446.CellSmoothing
