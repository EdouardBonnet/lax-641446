import Lax641446.TowerStability
import Lax641446.TowerDescent

/-!
---
title: The global function space descends with dimension at least the tower degree
type: lemma
---
Number all numerator coefficients in a single finite vector. The
vectors over the square ground field giving functions with the specified
local pole bounds form a ground-field subspace. Its dimension is at
least the tower degree, for every sufficiently large denominator window.
-/
namespace Lax641446.TowerGroundSpace
open Module Polynomial Lax641446.TowerField Lax641446.TowerJets Lax641446.TowerGlobalSpace
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def length (N : ℕ) (A : Finset K) (H : ℕ) := N*((A.card+1)*H+1)

def packing (N : ℕ) (A : Finset K) (H : ℕ) :
    Numerators N A H ≃ₗ[K] (Fin (length N A H) → K) :=
  (LinearEquiv.piCongrRight (fun _ : Fin N => degreeLTEquiv K ((A.card+1)*H+1))).trans
    ((LinearEquiv.curry K K (Fin N) (Fin ((A.card+1)*H+1))).symm.trans
      (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm))

def groundValue (F : Type) [Field F] [Algebra F K] {r n : ℕ} (L : Level K r n) (A : Finset K) (H : ℕ)
    (x : Fin (length (r^n) A H) → F) : L.F :=
  fieldValue L A H ((packing (r^n) A H).symm (Lax641446.TowerDescent.extend F K _ x))

axiom twist_entry {N : ℕ} {A : Finset K} {H : ℕ} (σ : K ≃+* K) (P : Numerators N A H) (i : Fin (length N A H)) :
    packing N A H (Lax641446.TowerStability.twist σ P) i=σ (packing N A H P i)

axiom dimension (F : Type) [Field F] [Fintype F] [Algebra F K] [CharP K 2] [IsAlgClosed K]
    (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ W : Submodule F (Fin (length N A H) → F), N≤Module.finrank F W ∧
      ∀ x, x∈W ↔ allowed L (r+1) (groundValue F L A H x)

end
end Lax641446.TowerGroundSpace
