import Lax641446.TowerField
import Lax641446.TowerPlaces
import Lax641446.TowerEvaluations

/-!
---
title: Complete splitting and integral evaluations at every good finite place
type: lemma
---
Above a good base series the tower has one branch for each list of
successor choices. All generators are integral on these branches,
their residue tuples distinguish them, and they give the full scalar
extension of the global field.
-/
namespace Lax641446.TowerGoodFiber
open Lax641446.TowerField Lax641446.TowerInfinity Lax641446.TowerIntegral
open scoped TensorProduct
noncomputable section
variable {K : Type} [Field K]

abbrev Points (r n : ℕ) := Fin n → Fin r

def RegularTuples (r n : ℕ) (x : PowerSeries K) (y : Points r n → Fin (n+1) → PowerSeries K) : Prop :=
  (∀ u, y u (Fin.last n)=x) ∧
  (∀ u (i : Fin n), (incl K (y u i.castSucc))^r+incl K (y u i.castSucc)=rhs r (incl K (y u i.succ))) ∧
  (∀ u i, (y u i).constantCoeff^r+(y u i).constantCoeff≠0) ∧
  Function.Injective (fun u i => (y u i).constantCoeff)

axiom tuples [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (x : PowerSeries K)
    (outside : x.constantCoeff^(2^s)+x.constantCoeff≠0) :
    ∃ y, RegularTuples (2^s) n x y

axiom realization [CharP K 2] [IsAlgClosed K] [Algebra (RatFunc K) (LaurentSeries K)] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (x : PowerSeries K)
    (at_base : algebraMap (RatFunc K) (LaurentSeries K) RatFunc.X⁻¹ = incl K x)
    (outside : x.constantCoeff^(2^s)+x.constantCoeff≠0) :
    ∃ (y : Points (2^s) n → Fin (n+1) → PowerSeries K)
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] (Points (2^s) n → LaurentSeries K)),
      RegularTuples (2^s) n x y ∧ ∀ u i, e (1 ⊗ₜ[RatFunc K] L.x i) u=incl K (y u i)

end
end Lax641446.TowerGoodFiber
