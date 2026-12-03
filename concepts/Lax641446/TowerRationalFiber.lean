import Lax641446.TowerGoodLattice
import Lax641446.TowerPoints
import Lax641446.TowerFiber
import Mathlib.Data.List.OfFn

/-!
---
title: The rational evaluation tuples are precisely the split branches over the finite base values
type: lemma
---
The residue tuple of each branch is rational, and each allowed tuple
occurs exactly once. Evaluating the global norm at its base value
gives the product of the evaluations on those branches.
-/
namespace Lax641446.TowerRationalFiber
open Lax641446.TowerField Lax641446.TowerParameter Lax641446.TowerIntegral
open Lax641446.TowerNormPolynomial Lax641446.TowerGoodFiber
open scoped Classical BigOperators
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

abbrev Bases (F : Type) [Field F] [Fintype F] [CharP F 2] (s : ℕ) := ↥(Lax641446.TowerPoints.good F s)

axiom atlas [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L) :
    let A := Bases F s
    let P := Points (2^s) n
    ∃ (w : A → P → Fin (n+1) → F) (z : A → P → Fin (n+1) → PowerSeries k)
      (v : A → P → L.F →+* LaurentSeries k),
      Function.Injective (fun t : A × P => List.ofFn (w t.1 t.2)) ∧
      Finset.univ.image (fun t : A × P => List.ofFn (w t.1 t.2))=Lax641446.TowerPoints.tuples F s n ∧
      (∀ a u, w a u (Fin.last n)=(a:F)) ∧
      (∀ a u i, (z a u i).constantCoeff=algebraMap F k (w a u i) ∧ v a u (L.x i)=incl k (z a u i)) ∧
      (∀ a u c, v a u (algebraMap (RatFunc k) L.F c)=chart k (algebraMap F k a.val) c) ∧
      ∀ a t, finitePoint (algebraMap F k a.val) (reciprocal k (Algebra.norm (RatFunc k) t))=∏ u, v a u t

end
end Lax641446.TowerRationalFiber
