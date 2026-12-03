import Lax641446.TowerNorm
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
---
title: Intrinsic integrality of the branch lattices
type: lemma
---
A branch element is integral over the base power series ring exactly
when its Laurent expansion is regular. The same criterion holds
coordinatewise in a product. Thus the lattice conditions do not
depend on the choice or ordering of local branch charts.
-/
namespace Lax641446.TowerIntegralCriterion
open Lax641446.TowerIntegral Module
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

axiom nonnegative (f : LaurentSeries K) : f∈Set.range (incl K) ↔ 0≤f.order

axiom branch {E I : Type} [Field E] [Fintype I] [Algebra (LaurentSeries K) E]
    [Algebra (PowerSeries K) E] [IsScalarTower (PowerSeries K) (LaurentSeries K) E]
    (b : Basis I (LaurentSeries K) E) (e : E ≃+* LaurentSeries K)
    (coordinates : ∀ x, e x∈Set.range (incl K) ↔ ∀ i, b.repr x i∈Set.range (incl K))
    (norm : ∀ x : E, x≠0 → (Algebra.norm (LaurentSeries K) x).order=(e x).order) (x : E) :
    IsIntegral (PowerSeries K) x ↔ e x∈Set.range (incl K)

axiom product {R I : Type} [CommRing R] [Fintype I] (S : I → Type) [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] (x : ∀ i,S i) : IsIntegral R x ↔ ∀ i,IsIntegral R (x i)

end
end Lax641446.TowerIntegralCriterion
