import Lax641446.TowerGroundSpace
import Lax641446Proofs.TowerFiniteWindow
import Mathlib.Tactic

namespace Lax641446Proofs.TowerGroundSpace
open Module Polynomial Lax641446.TowerField Lax641446.TowerJets Lax641446.TowerGlobalSpace
open Lax641446.TowerGroundSpace Lax641446.TowerStability Lax641446.TowerDescent
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerGroundSpace.twist_entry
---
The coordinate at a numbered position is a particular polynomial
coefficient. Coefficientwise substitution transforms this entry by
the automorphism of constants.
-/
theorem twist_entry {N : ℕ} {A : Finset K} {H : ℕ} (σ : K ≃+* K) (P : Numerators N A H) (i : Fin (length N A H)) :
    packing N A H (twist σ P) i=σ (packing N A H P i) := by
  let u : Fin N × Fin ((A.card+1)*H+1) := finProdFinEquiv.symm i
  change ((P u.1 : Polynomial K).map σ.toRingHom).coeff u.2=σ ((P u.1 : Polynomial K).coeff u.2)
  exact Polynomial.coeff_map ..

theorem inWindow (F : Type) [Field F] [Fintype F] [Algebra F K] [CharP K 2] [IsAlgClosed K]
    (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∀ H≥Lax641446.TowerAlgorithmBounds.window r n N, ∃ W : Submodule F (Fin (length N A H) → F), N≤Module.finrank F W ∧
      ∀ x, x∈W ↔ allowed L (r+1) (groundValue F L A H x) := by
  let r := 2^s
  let N := r^n
  let A := fixed K r
  let σ := iterateFrobeniusEquiv K 2 (s+s)
  have action (a : K) : σ a=a^Fintype.card F := by rw [iterateFrobeniusEquiv_def,size,pow_add,pow_two]
  have fixes : ∀ a∈A, σ a=a := by
    intro a ha
    have h := (Lax641446.TowerGlobalSpace.fixed_points (K:=K) s positive).2 a |>.mp ha
    rw [action,size,pow_two,pow_mul,h,h]
  dsimp only
  intro H room
  obtain ⟨W,lower,member⟩ := Lax641446.TowerFiniteWindow.dimension s positive n L liftable H room
  let e := packing N A H
  let V := W.map e.toLinearMap
  have stable (x) (hx : x∈V) : (fun i => (x i)^Fintype.card F)∈V := by
    obtain ⟨P,hP,rfl⟩ := hx
    refine ⟨twist σ P,(member _).mpr (Lax641446.TowerStability.invariant σ L liftable A fixes H _ P ((member P).mp hP)),?_⟩
    funext i; exact (Lax641446.TowerGroundSpace.twist_entry σ P i).trans (action _)
  have equal := Lax641446.TowerDescent.dimension (F:=F) V stable
  refine ⟨rational F V,lower.trans_eq ((e.finrank_map_eq W).symm.trans equal.symm),fun x => ?_⟩
  change extend F K _ x∈W.map e.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]
  exact member _

/--
---
conclusion: Lax641446.TowerGroundSpace.dimension
---
Number the coefficients of the bounded numerators to obtain an ordinary
coordinate subspace over the algebraic closure. Raising coefficients
to the ground-field cardinality fixes every exceptional base value,
since that cardinality is the square of r. The invariance of the global
function space makes its coordinate subspace Frobenius-stable. Descent
preserves its dimension and identifies its ground-field vectors.
-/
theorem dimension (F : Type) [Field F] [Fintype F] [Algebra F K] [CharP K 2] [IsAlgClosed K]
    (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ W : Submodule F (Fin (length N A H) → F), N≤Module.finrank F W ∧
      ∀ x, x∈W ↔ allowed L (r+1) (groundValue F L A H x) := by
  exact ⟨_,inWindow F s positive size n L liftable⟩

end
end Lax641446Proofs.TowerGroundSpace
