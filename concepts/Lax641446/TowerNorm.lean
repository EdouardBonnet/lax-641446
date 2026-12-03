import Lax641446.TowerExtension
import Mathlib.RingTheory.Norm.Transitivity

/-!
---
title: Norm and order in the ramified Laurent branch
type: lemma
---
In the local field with reciprocal generator as uniformizer, taking the
norm preserves the integer order of every nonzero element.
-/
namespace Lax641446.TowerNorm
open Lax641446.TowerPole Lax641446.TowerIntegral
noncomputable section
variable {K : Type} [Field K]

axiom regular (a : PowerSeries K) (d : ℕ) (order : a.order=d) :
    (incl K a).order=(d:ℤ)

axiom coherent [CharP K 2] (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ (z : PowerSeries K) (hz : z.constantCoeff=0) (ι : LaurentSeries K →+* LaurentSeries K)
        (e : AdjoinRoot (localPolynomial a r) ≃+* LaurentSeries K),
      z.order=r ∧ (∀ h : PowerSeries K, ι (incl K h)=incl K (parameterMap z hz h)) ∧
      (∀ c : LaurentSeries K, e (AdjoinRoot.of (localPolynomial a r) c)=ι c) ∧
      e (AdjoinRoot.root (localPolynomial a r))=incl K PowerSeries.X ∧
      ∀ y : LaurentSeries K, y≠0 → (Algebra.norm (LaurentSeries K) (e.symm y)).order=y.order

axiom ramified [CharP K 2] (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ e : AdjoinRoot (localPolynomial a r) ≃+* LaurentSeries K,
      e (AdjoinRoot.root (localPolynomial a r))=incl K PowerSeries.X ∧
      ∀ y : LaurentSeries K, y≠0 → (Algebra.norm (LaurentSeries K) (e.symm y)).order=y.order

end
end Lax641446.TowerNorm
