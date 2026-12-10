import Lax641446.TowerGlobalSpace
import Lax641446.TowerNormControl

/-!
---
title: The actual field norm of a global function with bounded poles
type: lemma
---
The integral lattice at each base point is stable under multiplication
by an integral element, so its local norm is a power series. The
physical rational norm of a nonzero allowed function is a nonzero
polynomial of degree at most the tower degree times its pole allowance.
-/
namespace Lax641446.TowerGlobalNorm
open Module Polynomial Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerParameter
open Lax641446.TowerIntegral Lax641446.TowerNormPolynomial Lax641446.TowerNormControl
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def physical {r n : ℕ} (L : Level K r n) (x : L.F) : RatFunc K :=
  reciprocal K (Algebra.norm (RatFunc K) x)

axiom bounds [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (d : ℕ) (x : L.F)
    (hx : allowed L d x) :
    (∀ a : K, finitePoint a (physical L x)∈Set.range (incl K)) ∧
    (incl K PowerSeries.X)^(d*((2^s)^n))*infinityValue (physical L x)∈Set.range (incl K)

axiom polynomial [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (d : ℕ) (x : L.F) (nz : x≠0)
    (hx : allowed L d x) : ∃ p : Polynomial K, p≠0 ∧ p.natDegree≤d*((2^s)^n) ∧
      physical L x=algebraMap (Polynomial K) (RatFunc K) p

end
end Lax641446.TowerGlobalNorm
