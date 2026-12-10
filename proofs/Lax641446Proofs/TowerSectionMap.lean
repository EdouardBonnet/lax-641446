import Lax641446.TowerSectionMap
import Mathlib.Tactic

namespace Lax641446Proofs.TowerSectionMap
open Module Polynomial Lax641446.TowerField Lax641446.TowerJets Lax641446.TowerGroundSpace Lax641446.TowerPoleBounds
open Lax641446.TowerSectionMap Lax641446.TowerAmbient Lax641446.TowerLocalBasis Lax641446.TowerDescent
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] {r n : ℕ}

/--
---
conclusion: Lax641446.TowerSectionMap.linear
---
Extend coefficients from the finite field, unpack the numerator
polynomials and divide by the common denominator. All three maps are
linear and injective. Reindexing the monomial coordinates and applying
the inverse coordinate map of the tower basis preserves both properties.
-/
theorem linear (F : Type) [Field F] [Algebra F K] (L : Level K r n) (A : Finset K) (H : ℕ) :
    letI := (constants F L).toAlgebra
    ∃ e : (Fin (length (r^n) A H) → F) →ₗ[F] L.F, Function.Injective e ∧
      ∀ v, e v=groundValue F L A H v := by
  let N := r^n
  let m := length N A H
  let := (scalar L).toAlgebra
  let : IsScalarTower K (RatFunc K) L.F := IsScalarTower.of_algebraMap_eq' rfl
  let := (constants F L).toAlgebra
  let : IsScalarTower F K L.F := IsScalarTower.of_algebraMap_eq' rfl
  let reorder := LinearEquiv.funCongrLeft K (RatFunc K) (numbering r n)
  let basis := L.basis.equivFun.symm.restrictScalars K
  let build := basis.toLinearMap.comp (reorder.toLinearMap.comp (coordinates N A H))
  let unpack := (packing N A H).symm
  let prep := (unpack.restrictScalars F).toLinearMap.comp (extend F K m)
  let out := (build.restrictScalars F).comp prep
  have extinj : Function.Injective (extend F K m) := fun x y eq => funext fun j =>
    (algebraMap F K).injective (congrFun eq j)
  have inj := basis.injective.comp (reorder.injective.comp (Lax641446.TowerAmbient.ambient N A H).1)
  exact ⟨out,inj.comp (unpack.injective.comp extinj),fun _ => rfl⟩

end
end Lax641446Proofs.TowerSectionMap
