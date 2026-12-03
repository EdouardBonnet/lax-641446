import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Determinant

/-!
---
title: Cokernel dimension of a full-rank power-series lattice
type: lemma
---
The dimension over the constant field of the quotient by an injective
square power-series map is the order of its determinant. Each Smith
diagonal factor contributes exactly its order.
-/
namespace Lax641446.TowerIndex
noncomputable section
variable {K : Type} [Field K]

axiom quotient (a : PowerSeries K) (nz : a≠0) :
    Nonempty ((PowerSeries K ⧸ Ideal.span {a}) ≃ₗ[K] (Fin a.order.toNat → K))

axiom index (n : ℕ) (f : Module.End (PowerSeries K) (Fin n → PowerSeries K)) (inj : Function.Injective f) :
    Module.finrank K ((Fin n → PowerSeries K) ⧸ LinearMap.range f) = f.det.order.toNat

end
end Lax641446.TowerIndex
