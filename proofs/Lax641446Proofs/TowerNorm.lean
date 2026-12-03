import Lax641446.TowerNorm
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace Lax641446Proofs.TowerNorm
open Polynomial Lax641446.TowerIntegral Lax641446.TowerPole
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerNorm.regular
---
In the Laurent field all negative coefficients of a power series vanish.
The smallest nonzero power-series coefficient is consequently also its
first nonzero Laurent coefficient.
-/
theorem regular (a : PowerSeries K) (d : ℕ) (order : a.order=d) :
    (incl K a).order=(d:ℤ) := by
  obtain ⟨atD,below⟩ := PowerSeries.order_eq_nat.mp order
  let v := incl K a
  have coeff : v.coeff (d:ℤ)≠0 := by simpa only [v,incl,LaurentSeries.coe_algebraMap,LaurentSeries.coeff_coe_powerSeries] using atD
  have nz : v≠0 := HahnSeries.ne_zero_of_coeff_ne_zero coeff
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero coeff)
  by_contra! lt
  have lead := HahnSeries.coeff_order_eq_zero.not.mpr nz
  change (a : LaurentSeries K).coeff v.order≠0 at lead
  rw [PowerSeries.coeff_coe] at lead
  split at lead
  · exact lead rfl
  · rename_i h
    exact lead (below _ (by omega))

private theorem ord_zpow {x : LaurentSeries K} (nz : x≠0) (n : ℤ) :
    (x^n).order=n*x.order := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,HahnSeries.order_pow,nsmul_eq_mul]
  | negSucc n =>
    let b := x^(n+1)
    have bnz : b≠0 := pow_ne_zero _ nz
    have h := HahnSeries.order_mul bnz (inv_ne_zero bnz)
    rw [mul_inv_cancel₀ bnz,HahnSeries.order_one] at h
    rw [show b.order = (n+1:ℕ)*x.order by simp [b,HahnSeries.order_pow]] at h
    rw [zpow_negSucc]; change b⁻¹.order=_
    push_cast at h
    rw [Int.negSucc_eq]
    linear_combination h.symm

/--
---
conclusion: Lax641446.TowerNorm.coherent
---
The reciprocal polynomial gives the norm of the new uniformizer. For
a power-series unit, both it and its inverse are integral. Their norms
therefore lie in the base power-series ring and multiply to 1. Factoring
any Laurent series into a uniformizer power and a unit gives the formula
for every integer order.
-/
theorem coherent [CharP K 2] (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ (z : PowerSeries K) (hz : z.constantCoeff=0) (ι : LaurentSeries K →+* LaurentSeries K)
        (e : AdjoinRoot (localPolynomial a r) ≃+* LaurentSeries K),
      z.order=r ∧ (∀ h : PowerSeries K, ι (incl K h)=incl K (parameterMap z hz h)) ∧
      (∀ c : LaurentSeries K, e (AdjoinRoot.of (localPolynomial a r) c)=ι c) ∧
      e (AdjoinRoot.root (localPolynomial a r))=incl K PowerSeries.X ∧
      ∀ y : LaurentSeries K, y≠0 → (Algebra.norm (LaurentSeries K) (e.symm y)).order=y.order := by
  let R := PowerSeries K
  let F := LaurentSeries K
  let p := localPolynomial a r
  let E := AdjoinRoot p
  let J := incl K
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have : CharP (LaurentSeries K) 2 := IsFractionRing.charP_of_isFractionRing (PowerSeries K) 2
  obtain ⟨hm,_,irr⟩ := Lax641446.TowerPole.reciprocal_data a order r large
  have : Fact (Irreducible p) := ⟨irr⟩
  have monic : p.Monic := hm.map _
  let pb := AdjoinRoot.powerBasis monic.ne_zero
  have : Module.Finite F E := pb.finite
  have rootnorm : Algebra.norm F (AdjoinRoot.root p)=J a := by
    change Algebra.norm F pb.gen=J a
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb,AdjoinRoot.minpoly_powerBasis_gen_of_monic monic]
    simp [p,localPolynomial,reciprocal,coeff_X_pow,show 0≠r by omega,show 0≠r-1 by omega,CharTwo.neg_eq,J,incl]
  have ao : (J a).order=1 := Lax641446.TowerNorm.regular a 1 order
  have anz : J a≠0 := by intro eq; simp [eq] at ao
  obtain ⟨z,hz,ι,e,zo,base,coeff,root⟩ := Lax641446.TowerExtension.realize a order r large
  obtain ⟨_,_,_,integral⟩ := Lax641446.TowerIntegral.local_field r (by omega) z zo hz
  have comm : e.toRingHom.comp (algebraMap R E)=J.comp (parameterMap z hz) :=
    RingHom.ext (fun x => (coeff (J x)).trans (base x))
  have image (x : R) : ∃ b : R, J b=Algebra.norm F (e.symm (J x)) := by
    have h := (integral (J x)).mpr ⟨x,rfl⟩
    have h' : IsIntegral R (e.symm (J x)) := by
      apply RingHom.IsIntegralElem.of_map (g:=e.toRingHom) e.injective
      rw [comm]; change (J.comp (parameterMap z hz)).IsIntegralElem (e (e.symm (J x)))
      rw [e.apply_symm_apply]; exact h
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm F h')
  have ud (v : Rˣ) : (Algebra.norm F (e.symm (J (v:R)))).order=0 := by
    obtain ⟨b,eb⟩ := image (v:R)
    obtain ⟨c,ec⟩ := image (↑(v⁻¹):R)
    have bc : b*c=1 := by
      apply IsFractionRing.injective R F; change J (b*c)=J 1
      rw [map_mul,eb,ec,←map_mul,←map_mul,←map_mul,v.mul_inv,map_one,map_one,map_one]
    have unit : IsUnit b := isUnit_iff_exists_inv.mpr ⟨c,bc⟩
    rw [←eb]; exact Lax641446.TowerNorm.regular b 0 (PowerSeries.order_zero_of_unit unit)
  refine ⟨z,hz,ι,e,zo,base,coeff,root,fun y nz => ?_⟩
  let b := y.powerSeriesPart
  have unit : IsUnit b := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    apply IsUnit.mk0; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [b] using (HahnSeries.coeff_order_eq_zero.not.mpr nz))
  have uo : (Algebra.norm F (e.symm (J b))).order=0 := unit.unit_spec ▸ ud unit.unit
  have unz : Algebra.norm F (e.symm (J b))≠0 := Algebra.norm_ne_zero_iff.mpr
    ((map_ne_zero_iff e.symm.toRingHom e.symm.injective).mpr ((map_ne_zero_iff J (IsFractionRing.injective R F)).mpr unit.ne_zero))
  have expr : y=(J PowerSeries.X)^y.order*J b := by
    calc y = HahnSeries.single y.order (1:K)*J b := y.single_order_mul_powerSeriesPart.symm
         _ = _ := by rw [RatFunc.single_zpow,show J PowerSeries.X=HahnSeries.single 1 1 from PowerSeries.coe_X]
  have gen : e.symm (J PowerSeries.X)=AdjoinRoot.root p := e.symm_apply_eq.mpr root.symm
  calc
    _ = (Algebra.norm F (e.symm ((J PowerSeries.X)^y.order*J b))).order := congrArg (fun h => (Algebra.norm F (e.symm h)).order) expr
    _ = _ := by rw [map_mul,map_zpow₀,gen,map_mul,Algebra.norm_zpow,rootnorm,HahnSeries.order_mul (zpow_ne_zero _ anz) unz,ord_zpow anz,ao,uo,mul_one,add_zero]

/--
---
conclusion: Lax641446.TowerNorm.ramified
---
Use the parameter realization that carries the reciprocal root to the
uniformizer and preserves norm orders.
-/
theorem ramified [CharP K 2] (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ e : AdjoinRoot (localPolynomial a r) ≃+* LaurentSeries K,
      e (AdjoinRoot.root (localPolynomial a r))=incl K PowerSeries.X ∧
      ∀ y : LaurentSeries K, y≠0 → (Algebra.norm (LaurentSeries K) (e.symm y)).order=y.order := by
  obtain ⟨_,_,_,e,_,_,_,root,norm⟩ := Lax641446.TowerNorm.coherent a order r large
  exact ⟨e,root,norm⟩

end
end Lax641446Proofs.TowerNorm
