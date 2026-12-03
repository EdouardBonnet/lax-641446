import Lax641446.TowerNormPolynomial
import Lax641446.EvaluationPencil

/-!
---
title: Constructing the quadratic evaluation certificate from local norms
type: lemma
---
A rational norm over the algebraic closure gives a polynomial certificate
over the ground field. It suffices to keep its factors at the observed
zero branches, with one factor for each zero position.
-/
namespace Lax641446.TowerNormControl
open Polynomial Lax641446.TowerIntegral Lax641446.TowerNormPolynomial Lax641446.EvaluationPencil
open scoped BigOperators Classical
noncomputable section
variable {K k : Type} [Field K] [Field k] [Algebra K k]

/-- The expansion in the inverse rational variable uses the reduced numerator and denominator. -/
def infinityValue {k : Type} [Field k] (f : RatFunc k) : LaurentSeries k :=
  let J := incl k
  let t := J PowerSeries.X
  f.num.eval₂ (J.comp PowerSeries.C) t⁻¹ / f.denom.eval₂ (J.comp PowerSeries.C) t⁻¹

axiom control [IsAlgClosed k] {m : ℕ} (L : Submodule K (Fin m → K)) (base : Fin m → K)
    (D : ℕ) (rate : ℝ) (budget : (D:ℝ)≤rate*m)
    (localNorms : ∀ g∈squareSpace L, g≠0 → ∃ f : RatFunc k, f≠0 ∧
      (∀ b, finitePoint b f∈Set.range (incl k)) ∧
      ((incl k PowerSeries.X)^D*infinityValue f∈Set.range (incl k)) ∧
      ∀ b∈Set.range base, ∃ u : Fin m → PowerSeries k,
        finitePoint (algebraMap K k b) f=incl k (∏ i,u i) ∧
        ∀ i, base i=b → g i=0 → (u i).constantCoeff=0) :
    NormControl L rate

end
end Lax641446.TowerNormControl
