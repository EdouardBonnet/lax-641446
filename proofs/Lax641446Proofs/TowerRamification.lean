import Lax641446.TowerRamification
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace Lax641446Proofs.TowerRamification
open Polynomial Lax641446.TowerIntegral Lax641446.TowerPole Lax641446.TowerRamification
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerRamification.reciprocal_equiv
---
The relation of the reciprocal root gives the original equation for
its inverse. This defines an embedding between two fields of the same
degree r, so it is an isomorphism of algebras over the local base.
-/
theorem reciprocal_equiv (a : PowerSeries K) (ord : a.order=1) (r : ℕ) (large : 1<r) :
    let p := equation r (incl K a)⁻¹
    let q := localPolynomial a r
    ∃ e : AdjoinRoot p ≃ₐ[LaurentSeries K] AdjoinRoot q,
      e (AdjoinRoot.root p)*AdjoinRoot.root q=1 := by
  let F := LaurentSeries K
  let t := incl K a
  let p := equation r t⁻¹
  let q := localPolynomial a r
  obtain ⟨hm,hd,irr⟩ := Lax641446.TowerPole.reciprocal_data a ord r large
  have irr' : Irreducible p := Lax641446.TowerPole.irreducible a ord r large
  have : Fact (Irreducible p) := ⟨irr'⟩
  have : Fact (Irreducible q) := ⟨irr⟩
  let w := AdjoinRoot.root q
  let Z := AdjoinRoot.of q t
  have tnz : t≠0 := by
    intro h
    have eq : a=0 := IsFractionRing.injective (PowerSeries K) F (h.trans (map_zero _).symm)
    simp [eq] at ord
  have znz : Z≠0 := (AdjoinRoot.of q).injective.ne tnz |>.trans_eq (map_zero (AdjoinRoot.of q))
  have relation := AdjoinRoot.eval₂_root q
  have rel : w^r = Z*(1+w^(r-1)) := by
    change (localPolynomial a r).eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q)=0 at relation
    simp only [localPolynomial,reciprocal,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C] at relation
    change w^r-(Z*w^(r-1)+Z)=0 at relation
    linear_combination relation
  have wnz : w≠0 := by
    intro h; rw [h,zero_pow (by omega),zero_pow (by omega),add_zero,mul_one] at rel
    exact znz rel.symm
  have rootEquation : (w⁻¹)^r+w⁻¹=Z⁻¹ := by
    have term : w⁻¹*w^r=w^(r-1) := by
      nth_rw 1 [show r=(r-1)+1 by omega]; rw [pow_succ]; field_simp
    apply mul_right_cancel₀ (pow_ne_zero r wnz)
    rw [add_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero r wnz),term,rel,inv_mul_cancel_left₀ znz]
  let j := Algebra.ofId F (AdjoinRoot q)
  have root : p.eval₂ j w⁻¹=0 := by
    simp only [p,equation,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,map_inv₀]
    exact sub_eq_zero.mpr rootEquation
  let f := AdjoinRoot.liftAlgHom p j w⁻¹ root
  have deg : p.natDegree=r := by
    have low : (X - C t⁻¹).natDegree<r := (natDegree_sub_le ..).trans_lt (by simpa using large)
    rw [show p=X^r+(X-C t⁻¹) by dsimp [p,equation]; ring,natDegree_add_eq_left_of_natDegree_lt (by simpa using low),natDegree_X_pow]
  have qdeg : q.natDegree=r := (hm.natDegree_map _).trans hd
  have : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis irr'.ne_zero).finite
  have : Module.Finite F (AdjoinRoot q) := (AdjoinRoot.powerBasis irr.ne_zero).finite
  have rank : Module.finrank F (AdjoinRoot p)=Module.finrank F (AdjoinRoot q) :=
    (finrank_quotient_span_eq_natDegree (f:=p)).trans (deg.trans (qdeg.symm.trans (finrank_quotient_span_eq_natDegree (f:=q)).symm))
  have bij : Function.Bijective f := ⟨f.injective,(f.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp f.injective⟩
  refine ⟨AlgEquiv.ofBijective f bij,?_⟩
  change f (AdjoinRoot.root p)*w=1
  rw [show f (AdjoinRoot.root p)=w⁻¹ from AdjoinRoot.liftAlgHom_root p j w⁻¹ root,inv_mul_cancel₀ wnz]

/--
---
conclusion: Lax641446.TowerRamification.step
---
Realize the reciprocal field and compose its parameter map with the
generator inversion. Norms are invariant under the algebra
isomorphism, so the same chart gives the generator, base substitution
and orders of the norms.
-/
theorem step [CharP K 2] (b : LaurentSeries K) (ord : b.order= -1) (r : ℕ) (large : 1<r) :
    let p := equation r b
    ∃ (z : PowerSeries K) (hz : z.constantCoeff=0) (ι : LaurentSeries K →+* LaurentSeries K)
        (e : AdjoinRoot p ≃+* LaurentSeries K),
      z.order=r ∧ (∀ h : PowerSeries K, ι (incl K h)=incl K (parameterMap z hz h)) ∧
      (∀ c : LaurentSeries K, e (AdjoinRoot.of p c)=ι c) ∧
      e (AdjoinRoot.root p)=(incl K PowerSeries.X)⁻¹ ∧
      ∀ y : LaurentSeries K, y≠0 → (Algebra.norm (LaurentSeries K) (e.symm y)).order=y.order := by
  obtain ⟨a,ao,ia⟩ := Lax641446.TowerExtension.inverse_at_pole b ord
  have beq : (incl K a)⁻¹=b := by rw [ia,inv_inv]
  rw [←beq]
  let p := equation r (incl K a)⁻¹
  let q := localPolynomial a r
  obtain ⟨j,hj⟩ := Lax641446.TowerRamification.reciprocal_equiv a ao r large
  obtain ⟨z,hz,ι,k,zo,base,coeff,root,norm⟩ := Lax641446.TowerNorm.coherent a ao r large
  refine ⟨z,hz,ι,j.toRingEquiv.trans k,zo,base,fun c => ?_,?_,fun y nz => ?_⟩
  · change k (j (algebraMap (LaurentSeries K) (AdjoinRoot p) c))=ι c
    rw [j.commutes]; exact coeff c
  · apply eq_inv_of_mul_eq_one_left
    change k (j (AdjoinRoot.root p))*incl K PowerSeries.X=1
    rw [←root,←map_mul,hj,map_one]
  · have eq := Algebra.norm_eq_of_algEquiv j.symm (k.symm y)
    exact (congrArg HahnSeries.order eq).trans (norm y nz)

end
end Lax641446Proofs.TowerRamification
