import Lax641446.TowerLocalBasis
import Mathlib.Tactic

namespace Lax641446Proofs.TowerLocalBasis
open Module Lax641446.TowerField Lax641446.TowerParameter Lax641446.TowerIntegral Lax641446.TowerLocalBasis
open scoped Classical BigOperators TensorProduct Matrix
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerLocalBasis.constants
---
Every finite Taylor chart and the Laurent chart at infinity embed a
constant as the same constant power series.
-/
theorem constants (u : Option K) (a : K) :
    place K u (algebraMap K (RatFunc K) a)=incl K (PowerSeries.C a) := by
  cases u with
  | some x => exact (Lax641446.TowerParameter.expansions K x 0).2.1 a
  | none =>
    change ((RatFunc.C a : RatFunc K):LaurentSeries K)=_
    rw [←RatFunc.algebraMap_C]
    exact (RatFunc.coe_coe (Polynomial.C a)).symm.trans (congrArg (incl K) (Polynomial.coe_C a))

private theorem chart_integral {E I : Type} [Field E] [Fintype I] [Algebra (LaurentSeries K) E]
    (b : Basis I (LaurentSeries K) E) (e : E ≃+* LaurentSeries K)
    (coordinates : ∀ x, e x∈Set.range (incl K) ↔ ∀ i,b.repr x i∈Set.range (incl K))
    (norm : ∀ x : E, x≠0 → (Algebra.norm (LaurentSeries K) x).order=(e x).order) :
    integralBasis b := by
  let := ((algebraMap (LaurentSeries K) E).comp (incl K)).toAlgebra
  let : IsScalarTower (PowerSeries K) (LaurentSeries K) E := IsScalarTower.of_algebraMap_eq' rfl
  intro x
  exact (Lax641446.TowerIntegralCriterion.branch b e coordinates norm x).trans (coordinates x)

private theorem product_integral {I : Type} [Fintype I] {E J : I → Type}
    [∀ i, Field (E i)] [∀ i, Algebra (LaurentSeries K) (E i)]
    (b : ∀ i,Basis (J i) (LaurentSeries K) (E i)) (h : ∀ i,integralBasis (b i)) :
    integralBasis (Pi.basis b) := by
  let (i : I) := ((algebraMap (LaurentSeries K) (E i)).comp (incl K)).toAlgebra
  intro x
  change IsIntegral (PowerSeries K) x ↔ _
  rw [Lax641446.TowerIntegralCriterion.product E]
  constructor
  · intro hx ⟨i,j⟩
    rw [Pi.basis_repr]
    exact (h i _).mp (hx i) j
  · intro hx i
    apply (h i _).mpr
    exact fun j => by simpa only [Pi.basis_repr] using hx ⟨i,j⟩

private theorem transport {I J A S : Type} [CommRing A] [CommRing S]
    [Algebra (LaurentSeries K) A] [Algebra (LaurentSeries K) S]
    (b : Basis I (LaurentSeries K) S) (h : integralBasis b)
    (e : A ≃ₐ[LaurentSeries K] S) (j : I ≃ J) :
    integralBasis ((b.map e.symm.toLinearEquiv).reindex j) := by
  intro x
  have comm : e.toRingHom.comp ((algebraMap (LaurentSeries K) A).comp (incl K)) =
      (algebraMap (LaurentSeries K) S).comp (incl K) := by ext a; exact e.commutes _
  have same := RingHom.IsIntegralElem.map_iff
    (f:=(algebraMap (LaurentSeries K) A).comp (incl K)) (g:=e.toRingHom) (x:=x) e.injective
  rw [comm] at same
  rw [show regular (K:=K) x ↔ regular (K:=K) (e x) from same.symm,h]
  simp only [Basis.repr_reindex_apply]
  change (∀ i,b.repr (e x) i∈_) ↔ ∀ i,b.repr (e x) (j.symm i)∈_
  exact j.symm.surjective.forall

private theorem assemble {A S I : Type} [CommRing A] [CommRing S] [Fintype I] [DecidableEq I]
    [Algebra (LaurentSeries K) A] [Algebra (LaurentSeries K) S]
    (N δ : ℕ) (bound : δ≤N) (b : Basis (Fin N) (LaurentSeries K) A)
    (power : Algebra.discr (LaurentSeries K) b=1) (e : A ≃ₐ[LaurentSeries K] S)
    (c : Basis I (LaurentSeries K) S) (integral : integralBasis c)
    (j : I ≃ Fin N) (order : (Algebra.discr (LaurentSeries K) c).order=2*δ) :
    ∃ (c' : Basis (Fin N) (LaurentSeries K) A) (δ' : ℕ),
      integralBasis c' ∧ δ'≤N ∧ (b.toMatrix c').det≠0 ∧ (b.toMatrix c').det.order=δ' := by
  let F := LaurentSeries K
  let c' := (c.map e.symm.toLinearEquiv).reindex j
  have discr : Algebra.discr F c'=Algebra.discr F c := by
    simp only [c',Basis.coe_reindex,Algebra.discr_reindex]
    exact (Algebra.discr_eq_discr_of_algEquiv c e.symm).symm
  have unit : IsUnit (b.toMatrix c').det := by
    rw [←LinearMap.toMatrix_id_eq_basis_toMatrix c' b]
    exact LinearEquiv.isUnit_det (LinearEquiv.refl F A) c' b
  refine ⟨c',δ,transport c integral e j,bound,unit.ne_zero,?_⟩
  have ord := Algebra.discr_of_matrix_vecMul b (b.toMatrix c')
  rw [Basis.toMatrix_map_vecMul,discr,power,mul_one] at ord
  rw [ord,HahnSeries.order_pow,nsmul_eq_mul] at order
  omega

/--
---
conclusion: Lax641446.TowerLocalBasis.exceptional
---
The infinite point and each nonzero fixed residue have one ramified
branch. Above zero use the product of all branches. In both cases
integrality is intrinsic, so its coordinate criterion transports back
to the scalar extension. The square of the transition determinant
equals the integral discriminant because the monomial discriminant is 1.
-/
theorem exceptional [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (a : Option K) (exceptional : ∀ x, a=some x → x^(2^s)=x) :
    letI := (place K a).toAlgebra
    let N := (2^s)^n
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
    ∃ (c : Basis (Fin N) (LaurentSeries K) (LaurentSeries K ⊗[RatFunc K] L.F)) (δ : ℕ),
      integralBasis c ∧ δ≤N ∧ (b.toMatrix c).det≠0 ∧ (b.toMatrix c).det.order=δ := by
  let F := LaurentSeries K
  let r := 2^s
  let N := r^n
  let v := place K a
  let := v.toAlgebra
  let b := (L.basis.baseChange F).reindex (numbering r n)
  have powone : Algebra.discr F b=1 := by
    simp only [b,Basis.coe_reindex,Algebra.discr_reindex]
    rw [Lax641446.TowerProduct.scalar_extension,L.trace_one s positive rfl,map_one]
  by_cases zero : a=some 0
  · subst a
    obtain ⟨D,e,_,_,order⟩ := Lax641446.TowerZeroFiber.identify s positive n L liftable
    have count : Fintype.card D.I ≤ N := by
      change Fintype.card D.I ≤ (2^s)^n
      rw [←D.degree]
      calc Fintype.card D.I = ∑ _ : D.I, 1 := by simp
           _ ≤ _ := Finset.sum_le_sum (fun i _ => by
             let := (D.basis i).index_nonempty
             exact Fintype.card_pos)
    let j : (Σ i,D.J i) ≃ Fin N := Fintype.equivOfCardEq (by rw [Fintype.card_sigma,Fintype.card_fin,D.degree])
    apply assemble N (N-Fintype.card D.I) (Nat.sub_le _ _) b powone e (Pi.basis D.basis)
      (product_integral D.basis (fun i => chart_integral _ _ (D.regular i) (D.norm i))) j
    rw [Nat.cast_sub count]
    exact_mod_cast order
  · have first : (Lax641446.TowerInfinity.rhs r (v RatFunc.X⁻¹)).order= -1 := by
      cases a with
      | none => exact (Lax641446.TowerPoleFiber.places (K:=K) s positive).1
      | some x => exact (Lax641446.TowerPoleFiber.places s positive).2 x (exceptional x rfl) (by simpa using zero)
    obtain ⟨D,e,_,_⟩ := Lax641446.TowerPoleFiber.identify s positive n L liftable v first
    have pos : 1≤N := by change 0 < (2^s)^n; positivity
    apply assemble N (N-1) (Nat.sub_le _ _) b powone e D.basis
      (chart_integral _ _ D.regular D.norm) (numbering r n)
    rw [Nat.cast_sub pos,Nat.cast_one]
    exact_mod_cast D.disc

end
end Lax641446Proofs.TowerLocalBasis
