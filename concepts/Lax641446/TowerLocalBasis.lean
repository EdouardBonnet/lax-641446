import Lax641446.TowerIntegralCriterion
import Lax641446.TowerZeroFiber
import Lax641446.TowerCodimension

/-!
---
title: Integral bases in the global monomial coordinates at all exceptional points
type: lemma
---
At each exceptional point the integral elements in the scalar extension
have an integral basis. The determinant of its coordinates in the
global monomials has order between zero and the degree of the tower.
-/
namespace Lax641446.TowerLocalBasis
open Module Lax641446.TowerField Lax641446.TowerParameter Lax641446.TowerIntegral
open scoped Classical TensorProduct
noncomputable section
variable {K : Type} [Field K]

def regular {A : Type} [CommRing A] [Algebra (LaurentSeries K) A] (x : A) : Prop :=
  ((algebraMap (LaurentSeries K) A).comp (incl K)).IsIntegralElem x

def integralBasis {I A : Type} [CommRing A] [Algebra (LaurentSeries K) A]
    (b : Basis I (LaurentSeries K) A) : Prop :=
  ∀ x, regular (K:=K) x ↔ ∀ i,b.repr x i∈Set.range (incl K)

def numbering (r n : ℕ) : (Fin n → Fin r) ≃ Fin (r^n) :=
  Fintype.equivOfCardEq (by simp)

def place (K : Type) [Field K] : Option K → RatFunc K →+* LaurentSeries K
  | none => atInfinity K
  | some a => chart K a

axiom constants (u : Option K) (a : K) :
    place K u (algebraMap K (RatFunc K) a)=incl K (PowerSeries.C a)

axiom exceptional [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (a : Option K) (exceptional : ∀ x, a=some x → x^(2^s)=x) :
    letI := (place K a).toAlgebra
    let N := (2^s)^n
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
    ∃ (c : Basis (Fin N) (LaurentSeries K) (LaurentSeries K ⊗[RatFunc K] L.F)) (δ : ℕ),
      integralBasis c ∧ δ≤N ∧ (b.toMatrix c).det≠0 ∧ (b.toMatrix c).det.order=δ

end
end Lax641446.TowerLocalBasis
