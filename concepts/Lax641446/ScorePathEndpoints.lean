import Lax641446.WidthThreshold
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
---
title: Comparison endpoints control conditional widths and centered amplitudes
type: lemma
---
Use the same random deleted-slot background for every endpoint. Averaging
the vertical path bounds the absolute width. Two oriented comparisons control
an ordered pair of widths. The two amplitude modes control a centered
amplitude after averaging a fresh independent amplitude.
-/
namespace Lax641446.ScorePathEndpoints
open MeasureTheory
noncomputable section
variable {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A]

def width (P : Measure Z) (lo hi : Z → ℝ) := ∫ z, hi z-lo z ∂P
def loss (P : Measure Z) (x y : Z → ℝ) := ∫ z, max (x z-y z) 0 ∂P
def center (P : Measure Z) (Q : Measure A) (H : A → Z → ℝ) (a : A) :=
  (∫ z, H a z ∂P) - ∫ a', (∫ z, H a' z ∂P) ∂Q

axiom vertical (P : Measure Z) (lo hi : Z → ℝ) :
    |width P lo hi| ≤ ∫ z, |hi z-lo z| ∂P

axiom ordered (P : Measure Z) (l h l' h' : Z → ℝ)
    (il : Integrable l P) (ih : Integrable h P) (il' : Integrable l' P) (ih' : Integrable h' P) :
    max (width P l h-width P l' h') 0≤loss P h h'+loss P l' l

axiom amplitude (P : Measure Z) (Q : Measure A) [IsProbabilityMeasure Q] (lo hi : Z → ℝ) (H : A → Z → ℝ)
    (il : Integrable lo P) (iu : Integrable hi P) (iH : ∀ a, Integrable (H a) P)
    (average : Integrable (fun a => ∫ z, H a z ∂P) Q)
    (lowLoss : Integrable (fun a => loss P lo (H a)) Q)
    (highLoss : Integrable (fun a => loss P (H a) hi) Q) :
    (∫ a, max (|center P Q H a|-width P lo hi) 0 ∂Q) ≤
      2*((∫ a, loss P lo (H a) ∂Q)+(∫ a, loss P (H a) hi ∂Q))

end
end Lax641446.ScorePathEndpoints
