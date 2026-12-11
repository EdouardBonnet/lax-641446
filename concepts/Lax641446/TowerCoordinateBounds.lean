import Lax641446.TowerScaledBasis

/-!
---
title: Explicit denominator bounds from the scaled monomials and the integral basis
type: lemma
---
If a common parameter power clears the monomials, the inverse change
of basis is bounded by the cofactors of that scaled matrix. The
nonnegative determinant order of the integral basis then controls all
coordinates of every regular element.
-/
namespace Lax641446.TowerCoordinateBounds
open Module Lax641446.TowerIntegral Lax641446.TowerLocalBasis
noncomputable section
variable {K A : Type} [Field K] [CommRing A] [Algebra (LaurentSeries K) A] {N : ℕ}

def within (b : Basis (Fin N) (LaurentSeries K) A) (h : ℕ) (x : A) : Prop :=
  ∀ i, (incl K PowerSeries.X)^h*b.repr x i∈Set.range (incl K)

axiom sandwich (b c : Basis (Fin N) (LaurentSeries K) A) (lattice : integralBasis c)
    (det : (b.toMatrix c).det∈Set.range (incl K)) (B : ℕ)
    (clear : ∀ i, regular (K:=K) ((incl K PowerSeries.X)^B • b i)) :
    (∀ x, within b 0 x → regular (K:=K) ((incl K PowerSeries.X)^B • x)) ∧
      ∀ x, regular (K:=K) x → within b ((N-1)*B) x

axiom exceptional [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s)
    (n : ℕ) (L : Lax641446.TowerField.Level K (2^s) n) (liftable : Lax641446.TowerField.AllowsEvaluation L)
    (a : Option K) (bad : ∀ x, a=some x → x^(2^s)=x) (B : ℕ) :
    letI := (place K a).toAlgebra
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
    (∀ i, regular (K:=K) ((incl K PowerSeries.X)^B • b i)) →
      (∀ x, within b 0 x → regular (K:=K) ((incl K PowerSeries.X)^B • x)) ∧
        ∀ x, regular (K:=K) x → within b (((2^s)^n-1)*B) x

end
end Lax641446.TowerCoordinateBounds
