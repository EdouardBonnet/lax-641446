import Lax641446.TowerExtension
import Mathlib.Tactic

namespace Lax641446Proofs.TowerExtension
open Polynomial Lax641446.TowerPole Lax641446.TowerIntegral Lax641446.TowerLattice
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerExtension.inverse_at_pole
---
The inverse of a series of order -1 has order 1. Extracting its leading
power leaves a power series with nonzero constant term.
-/
theorem inverse_at_pole (b : LaurentSeries K) (pole : b.order = -1) :
    ∃ a : PowerSeries K, a.order=1 ∧ incl K a = b⁻¹ := by
  have nz : b≠0 := by intro e; simp [e] at pole
  have mul := HahnSeries.order_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,HahnSeries.order_one,pole] at mul
  have ord : (b⁻¹).order=1 := by omega
  let u := LaurentSeries.powerSeriesPart b⁻¹
  have nonzero : u.constantCoeff≠0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [u] using (HahnSeries.coeff_order_eq_zero.not.mpr (inv_ne_zero nz))
  have unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr nonzero.isUnit
  refine ⟨PowerSeries.X*u,by rw [PowerSeries.order_mul,PowerSeries.order_X,PowerSeries.order_zero_of_unit unit,add_zero],?_⟩
  have eq := LaurentSeries.X_order_mul_powerSeriesPart (n:=1) (f:=b⁻¹) (by simpa using ord.symm)
  change (algebraMap (PowerSeries K) (LaurentSeries K)) (PowerSeries.X*u)=b⁻¹
  rw [LaurentSeries.coe_algebraMap]
  simpa only [pow_one,u] using eq

/--
---
conclusion: Lax641446.TowerExtension.realize
---
Sending the reciprocal root to w satisfies the local polynomial. The
integral power basis puts every power series in the image. Every Laurent
series is a quotient of power series, so this field embedding is onto.
-/
theorem realize (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ (z : PowerSeries K) (hz : z.constantCoeff=0) (ι : LaurentSeries K →+* LaurentSeries K)
        (e : AdjoinRoot (localPolynomial a r) ≃+* LaurentSeries K),
      z.order=r ∧ (∀ h : PowerSeries K, ι (incl K h) = incl K (parameterMap z hz h)) ∧
      (∀ c : LaurentSeries K, e (AdjoinRoot.of (localPolynomial a r) c) = ι c) ∧
      e (AdjoinRoot.root (localPolynomial a r))=incl K PowerSeries.X := by
  obtain ⟨z,zOrder,parameter⟩ := Lax641446.TowerPole.parameter a order r large
  have hz : z.constantCoeff=0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp (by rw [zOrder]; exact_mod_cast (show r≠0 by omega))
  obtain ⟨ι,_,base,_⟩ := Lax641446.TowerIntegral.local_field r (by omega) z zOrder hz
  let p := localPolynomial a r
  let J := incl K
  let w := J PowerSeries.X
  have val (v : PowerSeries K) : parameterMap z hz v = v.subst z := congrFun (PowerSeries.coe_substAlgHom (R:=K) (PowerSeries.HasSubst.of_constantCoeff_zero hz)) v
  have root : p.eval₂ ι w=0 := by
    have eq := congrArg J parameter
    change (localPolynomial a r).eval₂ ι w=0
    simp only [localPolynomial,reciprocal,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
    rw [show algebraMap (PowerSeries K) (LaurentSeries K) a=incl K a by rfl,base,val]
    change w^r-(J (a.subst z)*w^(r-1)+J (a.subst z))=0
    simp only [map_mul,map_add,map_one,map_pow] at eq
    change J (a.subst z)*(1+w^(r-1))=w^r at eq
    linear_combination -eq
  have : Fact (Irreducible p) := ⟨(Lax641446.TowerPole.reciprocal_data a order r large).2.2⟩
  let f := AdjoinRoot.lift ι w root
  have gen : f (AdjoinRoot.root p)=w := AdjoinRoot.lift_root root
  have coeff (c : LaurentSeries K) : f (AdjoinRoot.of p c)=ι c := AdjoinRoot.lift_of root
  have ps (v : PowerSeries K) : ∃ h, f h=J v := by
    obtain ⟨u,eq⟩ := (Lax641446.TowerLattice.basis r (by omega) z zOrder).surjective v
    refine ⟨∑ i : Fin r,(AdjoinRoot.root p)^(i:ℕ)*AdjoinRoot.of p (J (u i)),?_⟩
    rw [← eq]; simp only [assemble,map_sum,map_mul,map_pow,gen,coeff,show J=incl K by rfl,base,val,w]
  have onto : Function.Surjective f := by
    intro x; obtain ⟨u,v,_,eq⟩ := IsFractionRing.div_surjective (PowerSeries K) x
    obtain ⟨hu,eu⟩ := ps u; obtain ⟨hv,ev⟩ := ps v
    exact ⟨hu/hv,by rw [map_div₀,eu,ev]; exact eq⟩
  exact ⟨z,hz,ι,RingEquiv.ofBijective f ⟨f.injective,onto⟩,zOrder,base,coeff,gen⟩

end
end Lax641446Proofs.TowerExtension
