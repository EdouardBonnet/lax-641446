import Lax641446.TowerNormControl
import Mathlib.RingTheory.Algebraic.Basic

/-!
---
title: The rational parameter at the finite points and at infinity
type: lemma
---
The tower uses the reciprocal base parameter. Substitution of the
reciprocal is an involution of the rational field. Composing it with
Taylor expansion gives the finite charts in the geometric variable.
-/
namespace Lax641446.TowerParameter
open Lax641446.TowerIntegral Lax641446.TowerNormPolynomial Polynomial
noncomputable section
variable (K : Type) [Field K]

def reciprocal : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A:=Polynomial K) (K:=RatFunc K) (L:=RatFunc K) (g:=(aeval ((RatFunc.X : RatFunc K)⁻¹)).toRingHom)
    (by change Function.Injective (aeval ((RatFunc.X : RatFunc K)⁻¹))
        exact transcendental_iff_injective.mp (show Transcendental K (RatFunc.X : RatFunc K)⁻¹ by
          change ¬ IsAlgebraic K (RatFunc.X : RatFunc K)⁻¹
          rw [IsAlgebraic.inv_iff]; exact RatFunc.transcendental_X))

def chart (a : K) := (finitePoint a).comp (reciprocal K)

open scoped RatFunc in
def atInfinity : RatFunc K →+* LaurentSeries K := algebraMap _ _

axiom inversion : Function.Involutive (reciprocal K)

axiom expansions (a : K) (f : RatFunc K) :
    chart K a RatFunc.X⁻¹ = incl K (PowerSeries.C a + PowerSeries.X) ∧
    (∀ c : K, chart K a (algebraMap K (RatFunc K) c)=incl K (PowerSeries.C c)) ∧
    atInfinity K f=Lax641446.TowerNormControl.infinityValue (reciprocal K f)

end
end Lax641446.TowerParameter
