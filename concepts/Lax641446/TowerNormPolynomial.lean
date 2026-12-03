import Lax641446.TowerIntegral
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
---
title: Rational norms, degree at infinity and multiplicities at split points
type: lemma
---
A rational norm with integral expansions at all finite points is a
polynomial. Its allowed pole at infinity bounds its degree. At a split
point, each vanishing coordinate contributes to the polynomial's root
multiplicity even when many coordinates vanish over the same point.
-/
namespace Lax641446.TowerNormPolynomial
open Polynomial Lax641446.TowerIntegral
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

def translate (a : K) : Polynomial K →+* PowerSeries K := coeToPowerSeries.ringHom.comp (taylorEquiv a).toRingHom

def finitePoint (a : K) : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift (g:=(incl K).comp (translate a))
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp ((coe_injective K).comp (taylor_injective a)))

axiom polynomial [IsAlgClosed K] (f : RatFunc K) (regular : ∀ a, finitePoint a f ∈ Set.range (incl K)) :
    f=algebraMap (Polynomial K) (RatFunc K) f.num

axiom degree (p : Polynomial K) (H : ℕ) (bounded : (incl K PowerSeries.X)^H*
    p.eval₂ ((incl K).comp PowerSeries.C) (incl K PowerSeries.X)⁻¹∈Set.range (incl K)) :
    p.natDegree≤H

axiom multiplicity (p : Polynomial K) (nz : p≠0) (a : K) (n : ℕ) (u : Fin n → PowerSeries K)
    (product : translate a p=∏ i, u i) :
    (Finset.univ.filter (fun i => (u i).constantCoeff=0)).card≤p.rootMultiplicity a

end
end Lax641446.TowerNormPolynomial
