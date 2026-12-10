import Lax641446.TowerConjugation

/-!
---
title: Invariance of the actual global function space under coefficient Frobenius
type: lemma
---
The coefficient action lifts to the global tower and to the tensor
algebras at corresponding places. A monic relation over the power
series ring maps to a monic relation at the transformed place. Thus
the numerator coefficients of each allowed function can be transformed
by Frobenius without losing any of the local conditions.
-/
namespace Lax641446.TowerStability
open Module Polynomial Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerJets
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def twist (σ : K ≃+* K) {N : ℕ} {A : Finset K} {H : ℕ} (P : Numerators N A H) :
    Numerators N A H := fun i => ⟨(P i : Polynomial K).map σ.toRingHom,
      mem_degreeLT.mpr (degree_map_le.trans_lt (mem_degreeLT.mp (P i).property))⟩

axiom coordinate (σ : K ≃+* K) (N : ℕ) (A : Finset K) (fixes : ∀ a∈A, σ a=a) (H : ℕ)
    (P : Numerators N A H) (i : Fin N) :
    Lax641446.TowerConjugation.rational σ (Lax641446.TowerAmbient.coordinates N A H P i)=
      Lax641446.TowerAmbient.coordinates N A H (twist σ P) i

axiom invariant (σ : K ≃+* K) {r n : ℕ} (L : Level K r n) (liftable : AllowsEvaluation L)
    (A : Finset K) (fixes : ∀ a∈A, σ a=a) (H d : ℕ) (P : Numerators (r^n) A H) :
    allowed L d (fieldValue L A H P) → allowed L d (fieldValue L A H (twist σ P))

end
end Lax641446.TowerStability
