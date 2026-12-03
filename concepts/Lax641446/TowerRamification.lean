import Lax641446.TowerNorm
import Lax641446.TowerDiscriminant

/-!
---
title: The original tower equation at a simple pole
type: lemma
---
Inversion of the generator identifies the original equation with its
reciprocal Eisenstein equation over the same base. The realization of
the original branch records its scalar embedding, generator and norm
order in the same parameter.
-/
namespace Lax641446.TowerRamification
open Polynomial Lax641446.TowerIntegral Lax641446.TowerPole
noncomputable section
variable {K : Type} [Field K]

def equation (r : ℕ) (b : LaurentSeries K) : Polynomial (LaurentSeries K) := X^r+X-C b

axiom reciprocal_equiv (a : PowerSeries K) (ord : a.order=1) (r : ℕ) (large : 1<r) :
    let p := equation r (incl K a)⁻¹
    let q := localPolynomial a r
    ∃ e : AdjoinRoot p ≃ₐ[LaurentSeries K] AdjoinRoot q,
      e (AdjoinRoot.root p)*AdjoinRoot.root q=1

axiom step [CharP K 2] (b : LaurentSeries K) (ord : b.order= -1) (r : ℕ) (large : 1<r) :
    let p := equation r b
    ∃ (z : PowerSeries K) (hz : z.constantCoeff=0) (ι : LaurentSeries K →+* LaurentSeries K)
        (e : AdjoinRoot p ≃+* LaurentSeries K),
      z.order=r ∧ (∀ h : PowerSeries K, ι (incl K h)=incl K (parameterMap z hz h)) ∧
      (∀ c : LaurentSeries K, e (AdjoinRoot.of p c)=ι c) ∧
      e (AdjoinRoot.root p)=(incl K PowerSeries.X)⁻¹ ∧
      ∀ y : LaurentSeries K, y≠0 → (Algebra.norm (LaurentSeries K) (e.symm y)).order=y.order

end
end Lax641446.TowerRamification
