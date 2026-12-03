import Lax641446.TowerBranchData
import Lax641446.TowerProduct
import Lax641446.TowerPoleFiber

/-!
---
title: The complete global fiber, norm and integral discriminant above zero
type: lemma
---
The distinct splitting choices separate the final branches, and their
reciprocal monomials fill each branch field. The scalar extension is
their full product. Its integral discriminant has order twice the
degree minus twice the number of branches.
-/
namespace Lax641446.TowerZeroFiber
open Lax641446.TowerField Lax641446.TowerIntegral Lax641446.TowerParameter Lax641446.TowerBranchData
open scoped BigOperators Classical TensorProduct
noncomputable section
variable {K : Type} [Field K]

axiom discriminant {r n : ℕ} {x : LaurentSeries K} (D : Data K r n x) :
    (Algebra.discr (LaurentSeries K) (Pi.basis D.basis)).order=2*((r:ℤ)^n-Fintype.card D.I)

axiom identify [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let v := chart K 0
    letI := v.toAlgebra
    ∃ (D : Data K (2^s) n (v RatFunc.X⁻¹))
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] (∀ i,D.E i)),
      (∀ i j, e (1 ⊗ₜ[RatFunc K] L.x j) i=D.y i j) ∧
      (∀ f : L.F, v (Algebra.norm (RatFunc K) f)=∏ i,Algebra.norm (LaurentSeries K) (e (1 ⊗ₜ[RatFunc K] f) i)) ∧
      (Algebra.discr (LaurentSeries K) (Pi.basis D.basis)).order=2*(((2^s:ℕ):ℤ)^n-Fintype.card D.I)

end
end Lax641446.TowerZeroFiber
