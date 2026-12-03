import Lax641446.TowerRamifiedModel
import Mathlib.Tactic

namespace Lax641446Proofs.TowerRamifiedModel
open Lax641446.TowerIntegral Lax641446.TowerPole Lax641446.TowerRamification Lax641446.TowerRamifiedModel
open Lax641446.TowerLattice Module Polynomial
open scoped Classical BigOperators
noncomputable section

private theorem integral_iff {K E T : Type} [Field K] [Field E] [Field T] [Algebra E T]
    (c : E ≃+* LaurentSeries K) (e : T ≃+* LaurentSeries K) {r : ℕ} (pos : 0<r)
    (z : PowerSeries K) (hz : z.constantCoeff=0) (ord : z.order=r) (b : Basis (Fin r) E T)
    (powers : ∀ i, e (b i)=(incl K PowerSeries.X)^(i:ℕ))
    (base : ∀ f : PowerSeries K, e (algebraMap E T (c.symm (incl K f)))=incl K (parameterMap z hz f))
    (t : T) : e t∈Set.range (incl K) ↔ ∀ i, c (b.repr t i)∈Set.range (incl K) := by
  let lift (u : Fin r → PowerSeries K) (i : Fin r) := c.symm (incl K (u i))
  have assembled (u) : e (b.equivFun.symm (lift u))=incl K (assemble z u) := by
    rw [Basis.equivFun_symm_apply,assemble,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def,map_mul,powers,map_mul,map_pow]
    change e (algebraMap E T (c.symm (incl K (u i))))*_ = _*incl K ((u i).subst z)
    rw [base,mul_comm,show parameterMap z hz (u i)=(u i).subst z from
      congrFun (PowerSeries.coe_substAlgHom (R:=K) (PowerSeries.HasSubst.of_constantCoeff_zero hz)) _]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨u,hu⟩ := (Lax641446.TowerLattice.basis r pos z ord).surjective g
    have eq : b.equivFun.symm (lift u)=t := e.injective ((assembled u).trans ((congrArg (incl K) hu).trans hg))
    have coeff := congrArg b.equivFun eq
    rw [b.equivFun.apply_symm_apply] at coeff
    intro i
    refine ⟨u i,?_⟩
    exact (c.apply_symm_apply _).symm.trans (congrArg c (congrFun coeff i))
  · intro regular
    choose u hu using regular
    have eq : lift u=b.equivFun t := funext (fun i => c.injective ((c.apply_symm_apply _).trans (hu i)))
    refine ⟨assemble z u,?_⟩
    rw [←assembled,eq,b.equivFun.symm_apply_apply]

private theorem discr_change {E F T I : Type} [Field E] [Field F] [Field T] [Algebra E T] [Algebra F T]
    [Fintype I] [DecidableEq I] (c : E ≃+* F) (coherent : (algebraMap F T).comp c=algebraMap E T)
    (b : I → T) : c (Algebra.discr E b)=Algebra.discr F b := by
  change c.toRingHom (Algebra.traceMatrix E b).det=(Algebra.traceMatrix F b).det
  rw [c.toRingHom.map_det]
  congr 1
  ext i j
  exact Algebra.trace_eq_of_ringEquiv c coherent (b i*b j)

/--
---
conclusion: Lax641446.TowerRamifiedModel.construct
---
Take the reciprocal Eisenstein equation in the lower field's Laurent
coordinates. Its power basis transports to the specified lower field.
The Laurent isomorphism sends its root to the new uniformizer. The
power series expansion in that basis gives the integral criterion,
and changing the lower coordinates preserves the computed norm and
trace discriminant.
-/
theorem construct {K E : Type} [Field K] [Field E] [CharP K 2] (c : E ≃+* LaurentSeries K)
    (s : ℕ) (positive : 0<s) (b : E) (order : (c b).order= -1) : Nonempty (Extension K E c (2^s) b) := by
  let r := 2^s
  let F := LaurentSeries K
  let J := incl K
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  obtain ⟨a,ao,ha⟩ := Lax641446.TowerExtension.inverse_at_pole (c b) order
  let q := localPolynomial a r
  let T := AdjoinRoot q
  obtain ⟨mon,size,irr⟩ := Lax641446.TowerPole.reciprocal_data a ao r large
  have : Fact (Irreducible q) := ⟨irr⟩
  let w := AdjoinRoot.root q
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  have degree : q.natDegree=r := (mon.natDegree_map _).trans size
  have dim : pb.dim=r := degree
  let std : Basis (Fin r) F T := pb.basis.reindex (finCongr dim)
  have std_pow (i : Fin r) : std i=w^(i:ℕ) := by rw [show std i=pb.basis ((finCongr dim).symm i) from Basis.reindex_apply ..,pb.basis_eq_pow]; rfl
  let j : E →+* T := (AdjoinRoot.of q).comp c
  let _ := j.toAlgebra
  have sc : (algebraMap F T).comp c=algebraMap E T := rfl
  let B : Basis (Fin r) E T := std.mapCoeffs c.symm (by intro d x; simp only [Algebra.smul_def]; change AdjoinRoot.of q (c (c.symm d))*x=AdjoinRoot.of q d*x; rw [c.apply_symm_apply])
  have bp (i : Fin r) : B i=w^(i:ℕ) := (std.mapCoeffs_apply ..).trans (std_pow i)
  obtain ⟨z,hz,ι,e,zo,hι,he,ew,hNorm⟩ := Lax641446.TowerNorm.coherent a ao r large
  have base (f : PowerSeries K) : e (algebraMap E T (c.symm (J f)))=J (parameterMap z hz f) := by
    change e (AdjoinRoot.of q (c (c.symm (J f))))=_
    rw [c.apply_symm_apply,he,hι]
  have powers (i : Fin r) : e (B i)=(J PowerSeries.X)^(i:ℕ) := by rw [bp,map_pow,ew]
  let p := equation r (J a)⁻¹
  obtain ⟨iso,product⟩ := Lax641446.TowerRamification.reciprocal_equiv a ao r large
  have rec_root : iso (AdjoinRoot.root p)=w⁻¹ := eq_inv_of_mul_eq_one_left product
  have relation : (AdjoinRoot.root p)^r+AdjoinRoot.root p=AdjoinRoot.of p (J a)⁻¹ := by
    apply sub_eq_zero.mp
    have h := AdjoinRoot.eval₂_root p
    rw [show p=X^r+X-C (J a)⁻¹ by rfl,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at h
    exact h
  have relation' := congrArg iso relation
  simp only [map_add,map_pow,rec_root] at relation'
  refine ⟨{
    T := T
    chart := e
    generator := w⁻¹
    basis := B
    equation := ?_
    pole := ?_
    powers := ?_
    regular := integral_iff c e (by omega) z hz zo B powers base
    norm := ?_
    disc := ?_
    substitution := ⟨z,hz,zo,base⟩ }⟩
  · have right : iso (AdjoinRoot.of p (J a)⁻¹)=AdjoinRoot.of q (J a)⁻¹ := iso.commutes _
    exact relation'.trans (right.trans (congrArg (AdjoinRoot.of q) (by rw [show J a=(c b)⁻¹ from ha,inv_inv]; rfl)))
  · rw [map_inv₀,ew]
  · intro i; exact (bp i).trans (congrArg (fun t : T => t^(i:ℕ)) (inv_inv w).symm)
  · intro t nz
    rw [Algebra.norm_eq_of_ringEquiv c sc]
    have hn := hNorm (e t) ((map_ne_zero_iff e.toRingHom e.injective).mpr nz)
    rwa [e.symm_apply_apply] at hn
  · obtain ⟨δ,dord,dval⟩ := Lax641446.TowerDiscriminant.trace a ao s positive
    rw [discr_change c sc,show (B : Fin r → T)=(fun i : Fin r => w^(i:ℕ)) from funext bp,dval]
    have ord := Lax641446.TowerNorm.regular δ (2*(r-1)) dord
    exact ord.trans (by
      change ((2*(r-1):ℕ):ℤ)=2*((r:ℤ)-1)
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤r)]; norm_num)

end
end Lax641446Proofs.TowerRamifiedModel
