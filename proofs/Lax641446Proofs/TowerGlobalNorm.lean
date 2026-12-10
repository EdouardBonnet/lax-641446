import Lax641446.TowerGlobalNorm
import Mathlib.Tactic

namespace Lax641446Proofs.TowerGlobalNorm
open Module Polynomial Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerParameter
open Lax641446.TowerIntegral Lax641446.TowerNormPolynomial Lax641446.TowerNormControl
open Lax641446.TowerLocalBasis Lax641446.TowerGlobalNorm Lax641446.TowerJets
open scoped BigOperators Classical TensorProduct
noncomputable section
variable {K : Type} [Field K]

private theorem from_basis {A I : Type} [CommRing A] [Algebra (LaurentSeries K) A] [Fintype I] [DecidableEq I]
    (b : Basis I (LaurentSeries K) A) (ib : integralBasis b) (x : A) (hx : regular (K:=K) x) :
    Algebra.norm (LaurentSeries K) x∈Set.range (incl K) := by
  let J := incl K
  let O := PowerSeries K
  let T := LaurentSeries K
  let := ((algebraMap T A).comp J).toAlgebra
  have integral (j : I) : IsIntegral O (b j) := (ib _).mpr (fun i => by
    by_cases h : j=i
    · subst i; exact ⟨1,by simp⟩
    · exact ⟨0,by simp [h]⟩)
  have ix : IsIntegral O x := hx
  have entries (i j : I) : Algebra.leftMulMatrix b x i j∈Set.range J := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact (ib _).mp (ix.mul (integral j)) i
  choose Q h using entries
  let M : Matrix I I O := Q
  refine ⟨M.det,?_⟩
  rw [Algebra.norm_eq_matrix_det b,J.map_det]
  exact congrArg Matrix.det (Matrix.ext h)

private theorem split_norm {A I : Type} [CommRing A] [Algebra (LaurentSeries K) A] [Fintype I] [DecidableEq I]
    (e : A ≃ₐ[LaurentSeries K] (I → LaurentSeries K)) (x : A) (hx : regular (K:=K) x) :
    Algebra.norm (LaurentSeries K) x∈Set.range (incl K) := by
  let O := PowerSeries K
  let T := LaurentSeries K
  let J := incl K
  have comm : e.toRingHom.comp ((algebraMap T A).comp J)=algebraMap O (I → T) := by
    apply RingHom.ext; intro z; exact e.commutes (J z)
  have im := hx.map e.toRingHom
  change (e.toRingHom.comp ((algebraMap T A).comp J)).IsIntegralElem (e x) at im
  rw [comm] at im
  have basis : integralBasis (Pi.basisFun T I) := by
    intro z
    change IsIntegral O z ↔ ∀ i, (Pi.basisFun T I).repr z i∈Set.range J
    rw [Lax641446.TowerIntegralCriterion.product (fun _ : I => T)]
    exact forall_congr' fun i => IsIntegrallyClosed.isIntegral_iff
  have h := from_basis (Pi.basisFun T I) basis (e x) im
  exact (Algebra.norm_eq_of_algEquiv e x) ▸ h

private theorem local_bound [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (u : Option K) (d : ℕ) (x : L.F)
    (hx : regularAt L u d x) : (incl K PowerSeries.X)^(d*((2^s)^n))*place K u (Algebra.norm (RatFunc K) x)∈Set.range (incl K) := by
  let T := LaurentSeries K
  let v := place K u
  let := v.toAlgebra
  let S := T ⊗[RatFunc K] L.F
  let t : T := incl K PowerSeries.X
  let y : S := localValue L u d x
  have integral : regular (K:=K) y := hx
  have claim : Algebra.norm T y∈Set.range (incl K) := by
    by_cases bad : ∀ a, u=some a → a^(2^s)=a
    · obtain ⟨c,_,ib,_,_,_⟩ := Lax641446.TowerLocalBasis.exceptional s positive n L liftable u bad
      exact from_basis c ib y integral
    · push Not at bad
      obtain ⟨a,eq,ha⟩ := bad
      subst u
      let := (chart K a).toAlgebra
      have non : a^(2^s)+a≠0 := fun h => ha ((add_eq_zero_iff_eq_neg.mp h).trans (CharTwo.neg_eq a))
      obtain ⟨_,e,_,_,_,_⟩ := Lax641446.TowerGoodLattice.finite_place s positive n L liftable a non
      exact split_norm e y integral
  let := Module.Finite.of_basis L.basis
  have image : Algebra.norm T (1 ⊗ₜ[RatFunc K] x : S)=v (Algebra.norm (RatFunc K) x) :=
    Lax641446.TowerFiber.norm x
  have eq : Algebra.norm T y=t^(d*((2^s)^n))*v (Algebra.norm (RatFunc K) x) := by
    change Algebra.norm T (t^d • (1 ⊗ₜ[RatFunc K] x : S))=_
    rw [Algebra.smul_def (t^d) (1 ⊗ₜ[RatFunc K] x : S),map_mul,Algebra.norm_algebraMap_of_basis (L.basis.baseChange T),Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,image]
  exact eq ▸ claim

/--
---
conclusion: Lax641446.TowerGlobalNorm.bounds
---
In an integral basis the multiplication matrix of an integral element
has power-series entries. Its determinant is therefore regular. The
same conclusion holds in a split product by multiplying its coordinates.
Base change of the norm and its value on base scalars translate the
infinite-place shift into the exponent d times the tower degree.
-/
theorem bounds [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (d : ℕ) (x : L.F)
    (hx : allowed L d x) :
    (∀ a : K, finitePoint a (physical L x)∈Set.range (incl K)) ∧
    (incl K PowerSeries.X)^(d*((2^s)^n))*infinityValue (physical L x)∈Set.range (incl K) := by
  constructor
  · intro a
    have fin := local_bound s positive n L liftable (some a) 0 x (hx.1 a)
    change place K (some a) (Algebra.norm (RatFunc K) x)∈Set.range (incl K)
    simpa only [zero_mul,pow_zero,one_mul] using fin
  · have inf := local_bound s positive n L liftable none d x hx.2
    change _*atInfinity K _∈_ at inf
    rw [(Lax641446.TowerParameter.expansions K 0 _).2.2] at inf
    exact inf

/--
---
conclusion: Lax641446.TowerGlobalNorm.polynomial
---
The norm of a nonzero field element is nonzero. Regularity at all
finite points makes the norm polynomial in the geometric variable.
Its order at infinity then bounds its polynomial degree.
-/
theorem polynomial [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (d : ℕ) (x : L.F) (nz : x≠0)
    (hx : allowed L d x) : ∃ p : Polynomial K, p≠0 ∧ p.natDegree≤d*((2^s)^n) ∧
      physical L x=algebraMap (Polynomial K) (RatFunc K) p := by
  let := Module.Finite.of_basis L.basis
  let f := physical L x
  have fn : f≠0 := (map_ne_zero_iff (reciprocal K) (reciprocal K).injective).mpr (Algebra.norm_ne_zero_iff.mpr nz)
  obtain ⟨fin,inf⟩ := Lax641446.TowerGlobalNorm.bounds s positive n L liftable d x hx
  have eq : f=algebraMap (Polynomial K) (RatFunc K) f.num := Lax641446.TowerNormPolynomial.polynomial f fin
  have den : f.denom=1 := (congrArg RatFunc.denom eq).trans (RatFunc.denom_algebraMap _)
  refine ⟨f.num,fun z => fn (eq.trans ((congrArg (algebraMap (Polynomial K) (RatFunc K)) z).trans (map_zero _))),?_,eq⟩
  apply Lax641446.TowerNormPolynomial.degree
  change _*infinityValue f∈_ at inf
  simpa only [infinityValue,den,eval₂_one,div_one] using inf

end
end Lax641446Proofs.TowerGlobalNorm
