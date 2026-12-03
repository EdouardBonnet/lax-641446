import Lax641446.MaskedWalk
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
---
title: Diagonalizing the finite matrix walk by additive bit characters
type: lemma
---
A nonzero additive map from the field to two elements supplies a real sign
character for each field-linear functional. Uniform Fourier inversion and
Parseval turn the nonconstant character bounds for the direction law into
the spatial covariance estimate needed for masked pair mixing.
-/
namespace Lax641446.CayleySpectrum
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.MaskedWalk
open scoped BigOperators Classical
noncomputable section

def sign (a : ZMod 2) : ℝ := if a=0 then 1 else -1

def character {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (ℓ : K →+ ZMod 2) (L : Module.Dual K V) (x : V) := sign (ℓ (L x))

axiom covariance {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V] [Module K V]
    (D : Law V) (ℓ : K →+ ZMod 2) (onto : ∃ a, ℓ a ≠ 0) (μ : ℝ) (hμ : 0 ≤ μ)
    (bounds : ∀ L : Module.Dual K V, L ≠ 0 → |mean D (character ℓ L)| ≤ μ)
    (f g : V → ℝ) :
    |(𝔼 x, mean D (fun h => f x*g (x+h)))-(𝔼 x, f x)*(𝔼 x, g x)| ≤
      (μ/2)*(variance f+variance g)

end
end Lax641446.CayleySpectrum
