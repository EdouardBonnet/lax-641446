import Lax641446.TowerIntegral
import Lax641446.TowerPole
import Mathlib.RingTheory.AdjoinRoot

/-!
---
title: Laurent field realization of the simple-pole extension
type: lemma
---
The reciprocal root becomes the new Laurent uniformizer. On the base
field the isomorphism is the substitution by the parameter of order r.
-/
namespace Lax641446.TowerExtension
open Polynomial Lax641446.TowerPole Lax641446.TowerIntegral
noncomputable section
variable {K : Type} [Field K]

axiom inverse_at_pole (b : LaurentSeries K) (pole : b.order = -1) :
    ∃ a : PowerSeries K, a.order=1 ∧ incl K a = b⁻¹

axiom realize (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ (z : PowerSeries K) (hz : z.constantCoeff=0) (ι : LaurentSeries K →+* LaurentSeries K)
        (e : AdjoinRoot (localPolynomial a r) ≃+* LaurentSeries K),
      z.order=r ∧ (∀ h : PowerSeries K, ι (incl K h) = incl K (parameterMap z hz h)) ∧
      (∀ c : LaurentSeries K, e (AdjoinRoot.of (localPolynomial a r) c) = ι c) ∧
      e (AdjoinRoot.root (localPolynomial a r))=incl K PowerSeries.X

end
end Lax641446.TowerExtension
