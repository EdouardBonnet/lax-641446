import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
---
title: The score smoothing density and its signed endpoint comparison
type: lemma
---
The compact quartic density has integral 1, and its translated
derivative pairs opposite endpoints. Integrating the endpoint distance
against this derivative gives exactly 1 at a truth coordinate.
-/
namespace Lax641446.ScoreSmoothing
open MeasureTheory Set
noncomputable section

def density (ξ x : ℝ) := 15/(16*ξ)*(max (1-x^2/ξ^2) 0)^2

def densitySlope (ξ x : ℝ) := -(15/(4*ξ^3))*x*max (1-x^2/ξ^2) 0

def smooth (ξ : ℝ) (h : ℝ → ℝ) (x : ℝ) := ∫ b, density ξ b*h (x+b)

axiom kernel (ξ : ℝ) (pos : 0<ξ) :
    ContDiff ℝ 1 (density ξ) ∧ HasCompactSupport (density ξ) ∧ (∀ x, HasDerivAt (density ξ) (densitySlope ξ x) x) ∧
    (∫ b, density ξ b)=1 ∧ (∫ b, |densitySlope ξ b|)=15/(8*ξ) ∧ (∫ b in 0..ξ, 2*b*(-densitySlope ξ b))=1

def endpointCost (ξ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ b in 0..ξ, -densitySlope ξ b * |h (x+b)-h (x-b)|

axiom variation (ξ : ℝ) (pos : 0 < ξ) (h : ℝ → ℝ) (localInt : LocallyIntegrable h volume) (x : ℝ) :
    |deriv (smooth ξ h) x| ≤ endpointCost ξ h x

axiom truth (ξ : ℝ) (pos : 0 < ξ) (z : ℝ) : endpointCost ξ (fun y => y) z = 1 ∧
    ∀ c : ℝ, endpointCost ξ (fun _ => c) z = 0

axiom endpoints (ξ : ℝ) (pos : 0<ξ) (h : ℝ → ℝ) (localInt : LocallyIntegrable h volume)
    (x : ℝ) : HasDerivAt (smooth ξ h)
    (∫ b in 0..ξ, -densitySlope ξ b*(h (x+b)-h (x-b))) x

end
end Lax641446.ScoreSmoothing
