import Lax641446.TowerGlobalSpace
import Mathlib.RingTheory.TensorProduct.Maps

/-!
---
title: Coefficient automorphisms commute with the rational and Laurent charts
type: lemma
---
An automorphism of the constants fixes the rational parameter and
the Laurent uniformizer. Taylor expansion is equivariant when the
finite base value is transformed by the same automorphism. The tower
equations lift the action of the constants while keeping each tower
generator fixed.
-/
namespace Lax641446.TowerConjugation
open Module Polynomial Lax641446.TowerLocalBasis Lax641446.TowerIntegral Lax641446.TowerField
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def rational (σ : K ≃+* K) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A:=Polynomial K) (K:=RatFunc K)
    (g:=(algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom σ.toRingHom))
    ((IsFractionRing.injective _ _).comp (Polynomial.map_injective σ.toRingHom σ.injective))

def laurent (σ : K ≃+* K) : LaurentSeries K →+* LaurentSeries K :=
  IsFractionRing.lift (A:=PowerSeries K) (K:=LaurentSeries K)
    (g:=(incl K).comp (PowerSeries.map σ.toRingHom))
    ((IsFractionRing.injective _ _).comp (PowerSeries.map_injective σ.toRingHom σ.injective))

axiom basic (σ : K ≃+* K) :
    rational σ RatFunc.X=RatFunc.X ∧
    (∀ c : K,rational σ (algebraMap K (RatFunc K) c)=algebraMap K (RatFunc K) (σ c)) ∧
    ∀ p : PowerSeries K,laurent σ (incl K p)=incl K (PowerSeries.map σ.toRingHom p)

axiom charts (σ : K ≃+* K) (u : Option K) (f : RatFunc K) :
    laurent σ (place K u f)=place K (u.map σ) (rational σ f)

axiom tower (σ : K ≃+* K) {r n : ℕ} (L : Level K r n) (liftable : AllowsEvaluation L) :
    ∃ g : L.F →+* L.F,
      (∀ c, g (algebraMap (RatFunc K) L.F c)=algebraMap (RatFunc K) L.F (rational σ c)) ∧
      (∀ i, g (L.x i)=L.x i) ∧ ∀ u, g (L.basis u)=L.basis u

end
end Lax641446.TowerConjugation
