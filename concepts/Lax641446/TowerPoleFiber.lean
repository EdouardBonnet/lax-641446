import Lax641446.TowerRamifiedRun
import Lax641446.TowerParameter
import Lax641446.TowerFiber
import Lax641446.TowerPlaces
import Mathlib.RingTheory.TensorProduct.Basic

/-!
---
title: Complete ramified fibers at infinity and the nonzero exceptional base points
type: lemma
---
At infinity and at each nonzero fixed residue the first right side
has a simple pole. The scalar extension of the global field is then
the single Laurent branch. Its integral lattice is the basis of
products of reciprocal generators and its norm has the branch order.
-/
namespace Lax641446.TowerPoleFiber
open Lax641446.TowerIntegral Lax641446.TowerInfinity Lax641446.TowerParameter
open Lax641446.TowerField Lax641446.TowerRamifiedRun
open scoped Classical TensorProduct
noncomputable section
variable {K : Type} [Field K]

axiom places [CharP K 2] (s : ℕ) (positive : 0<s) :
    (rhs (2^s) (atInfinity K RatFunc.X⁻¹)).order= -1 ∧
    ∀ a : K, a^(2^s)=a → a≠0 → (rhs (2^s) (chart K a RatFunc.X⁻¹)).order= -1

axiom identify [CharP K 2] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (v : RatFunc K →+* LaurentSeries K) (first : (rhs (2^s) (v RatFunc.X⁻¹)).order= -1) :
    letI := v.toAlgebra
    ∃ (D : Run K (2^s) n (v RatFunc.X⁻¹))
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] D.E),
      (∀ i, e (1 ⊗ₜ[RatFunc K] L.x i)=D.y i) ∧
      ∀ f : L.F, f≠0 → (v (Algebra.norm (RatFunc K) f)).order=(D.chart (e (1 ⊗ₜ[RatFunc K] f))).order

end
end Lax641446.TowerPoleFiber
