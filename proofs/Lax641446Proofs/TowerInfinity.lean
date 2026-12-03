import Lax641446.TowerInfinity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace Lax641446Proofs.TowerInfinity
open Polynomial Lax641446.TowerPole Lax641446.TowerIntegral Lax641446.TowerInfinity
noncomputable section
variable {K F : Type} [Field K] [Field F]

/--
---
conclusion: Lax641446.TowerInfinity.step
---
At infinity the inverse current generator is the uniformizer w. The
reciprocal of the next right-hand side is w to the r plus w, of order 1.
Local irreducibility descends along the current embedding. Substitution
of the ramified base parameter makes the new inverse uniformizer a root.
-/
theorem step (r : ℕ) (large : 1<r) (x : F) (v : F →+* LaurentSeries K)
    (pole : v x=(incl K PowerSeries.X)⁻¹) :
    let p := nextPolynomial r x
    Irreducible p ∧ p.natDegree=r ∧ ∃ next : AdjoinRoot p →+* LaurentSeries K,
      next (AdjoinRoot.root p) = (incl K PowerSeries.X)⁻¹ := by
  let J := incl K
  let w := J PowerSeries.X
  let a : PowerSeries K := PowerSeries.X^r + PowerSeries.X
  have ao : a.order=1 := by
    apply (PowerSeries.order_eq_nat (n:=1)).mpr
    constructor
    · simp [a,PowerSeries.coeff_X_pow,show 1≠r by omega]
    · intro n hn; have e : n=0 := by omega
      simp [a,e,show r≠0 by omega]
  have right : v (rhs r x)=(J a)⁻¹ := by simp [rhs,map_inv₀,pole,a,J]
  let p := nextPolynomial r x
  have low : (X-C (rhs r x)).natDegree<r := (natDegree_sub_le ..).trans_lt (by simpa using large)
  have lower : (X-C (rhs r x)).natDegree<((X:Polynomial F)^r).natDegree := by rwa [natDegree_X_pow]
  have degree := degree_lt_degree lower
  rw [degree_X_pow] at degree
  have shape : p=X^r+(X-C (rhs r x)) := by dsimp [p,nextPolynomial]; ring
  have monic : p.Monic := shape ▸ monic_X_pow_add degree
  have size : p.natDegree=r := by rw [shape,natDegree_add_eq_left_of_natDegree_lt lower,natDegree_X_pow]
  have irr : Irreducible p := monic.isPrimitive.irreducible_of_irreducible_map_of_injective v.injective (by
    simpa only [p,nextPolynomial,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,map_X,map_C,right] using Lax641446.TowerPole.irreducible a ao r large)
  obtain ⟨z,zo,eq⟩ := Lax641446.TowerPole.parameter a ao r large
  have hz : z.constantCoeff=0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp (by rw [zo]; exact_mod_cast (show r≠0 by omega))
  obtain ⟨ι,_,base,_⟩ := Lax641446.TowerIntegral.local_field r (by omega) z zo hz
  let t := ι (J a)
  have val : parameterMap z hz a = a.subst z := congrFun (PowerSeries.coe_substAlgHom (R:=K) (PowerSeries.HasSubst.of_constantCoeff_zero hz)) a
  have eqn : t*(1+w^(r-1))=w^r := by
    dsimp only [t,w,J]; rw [base,val]; simpa only [map_mul,map_add,map_one,map_pow] using congrArg (incl K) eq
  have wnz : w≠0 := by intro h; exact PowerSeries.X_ne_zero (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero J).symm))
  have tnz : t≠0 := by intro h; rw [h,zero_mul] at eqn; exact (pow_ne_zero _ wnz) eqn.symm
  have eqr : (w⁻¹)^r + w⁻¹ = t⁻¹ := by
    have index : (r-1)+1=r := by omega
    have term : w⁻¹*w^r=w^(r-1) := by nth_rw 1 [←index]; rw [pow_succ]; field_simp
    apply mul_right_cancel₀ (pow_ne_zero r wnz)
    rw [add_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero r wnz),term,←eqn,inv_mul_cancel_left₀ tnz]
  have root : p.eval₂ (ι.comp v) w⁻¹ = 0 := by
    simp only [p,nextPolynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,RingHom.comp_apply,right,map_inv₀]
    exact sub_eq_zero.mpr eqr
  exact ⟨irr,size,AdjoinRoot.lift (ι.comp v) w⁻¹ root,AdjoinRoot.lift_root root⟩

end
end Lax641446Proofs.TowerInfinity
