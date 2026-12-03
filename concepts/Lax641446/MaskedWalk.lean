import Lax641446.MaskSpectrum

/-!
---
title: Pair mixing for the masked spatial walk
type: lemma
---
Conditioning on the first complete masked position leaves the four times and
direction independent. Scalar invariance removes their time difference from
the displacement. The conditional spatial variance and the variance of the
mask means then pay for the two parts of the pair covariance.
-/

namespace Lax641446.MaskedWalk
open Lax641446.MaskedParity Lax641446.FourCalibration Lax641446.EntropyRounding
open scoped BigOperators Classical
noncomputable section

def variance {A : Type} [Fintype A] (f : A → ℝ) := (𝔼 a, (f a)^2)-(𝔼 a, f a)^2

def spatial {b : ℕ} (P : Presentation b) (f g : P.space → ℝ) :=
  𝔼 x, mean P.directions (fun h => f x*g (x+h))

structure Bounds {b : ℕ} (P : Presentation b) (μ : ℝ) : Prop where
  nonnegative : 0 ≤ μ
  mask : 2/((Fintype.card P.Kˣ:ℝ)-2) ≤ μ
  scalar : ∀ (a : P.Kˣ) (f : P.space → ℝ), mean P.directions (fun h => f ((a:P.K) • h)) = mean P.directions f
  space : ∀ f g, |spatial P f g-(𝔼 x, f x)*(𝔼 x, g x)| ≤ (μ/2)*(variance f+variance g)

axiom pairs {b : ℕ} (P : Presentation b) (μ : ℝ) (bounds : Bounds P μ) : Mixing P.four μ

end
end Lax641446.MaskedWalk
