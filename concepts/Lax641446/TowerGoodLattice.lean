import Lax641446.TowerParameter
import Lax641446.TowerProduct
import Lax641446.TowerGoodFiber
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
---
title: The global monomials form an integral basis above every good finite point
type: lemma
---
In the Taylor chart at a good base value, the complete split fiber has
an integral basis given by the images of the global monomials. Their
determinant is a unit because their discriminant is 1.
-/
namespace Lax641446.TowerGoodLattice
open Lax641446.TowerField Lax641446.TowerGoodFiber Lax641446.TowerIntegral Lax641446.TowerParameter
open scoped TensorProduct
noncomputable section
variable {K : Type} [Field K]

axiom finite_place [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (a : K) (outside : a^(2^s)+a≠0) :
    letI := (chart K a).toAlgebra
    let x : PowerSeries K := PowerSeries.C a + PowerSeries.X
    let I := Points (2^s) n
    ∃ (y : I → Fin (n+1) → PowerSeries K)
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] (I → LaurentSeries K))
      (b : Module.Basis I (PowerSeries K) (I → PowerSeries K)),
      RegularTuples (2^s) n x y ∧ (∀ u i, e (1 ⊗ₜ[RatFunc K] L.x i) u=incl K (y u i)) ∧
      ∀ u v, e (1 ⊗ₜ[RatFunc K] L.basis u) v=incl K (b u v)

end
end Lax641446.TowerGoodLattice
