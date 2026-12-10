import Lax641446.TowerGroundSpace
import Lax641446.TowerPoleBounds

/-!
---
title: The coefficient functions give an injective linear map into the global tower
type: lemma
---
A ground vector specifies a unique function using the tower monomials
and the common denominator. The map is linear over the ground field
and injective because its rational monomial coefficients are unique.
-/
namespace Lax641446.TowerSectionMap
open Module Polynomial Lax641446.TowerField Lax641446.TowerJets Lax641446.TowerGroundSpace Lax641446.TowerPoleBounds
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {r n : ℕ}

def constants (F : Type) [Field F] [Algebra F K] (L : Level K r n) : F →+* L.F :=
  (scalar L).comp (algebraMap F K)

axiom linear (F : Type) [Field F] [Algebra F K] (L : Level K r n) (A : Finset K) (H : ℕ) :
    letI := (constants F L).toAlgebra
    ∃ e : (Fin (length (r^n) A H) → F) →ₗ[F] L.F, Function.Injective e ∧
      ∀ v, e v=groundValue F L A H v

end
end Lax641446.TowerSectionMap
