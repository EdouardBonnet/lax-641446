import Lax641446.TowerAmbient
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

namespace Lax641446Proofs.TowerAmbient
open Polynomial Lax641446.TowerIntegral Lax641446.TowerAmbient
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerAmbient.ambient
---
The reciprocal indeterminate is transcendental. Dividing each polynomial
by the common nonzero denominator preserves injectivity. The bounded
numerators are parametrized by their coefficients.
-/
theorem ambient (N : ℕ) (A : Finset K) (H : ℕ) : Function.Injective (coordinates N A H) ∧
  Module.finrank K (LinearMap.range (coordinates N A H))=N*((A.card+1)*H+1) := by
  let v := (RatFunc.X : RatFunc K)⁻¹
  have trans : Transcendental K v := by
    change ¬ IsAlgebraic K (RatFunc.X : RatFunc K)⁻¹
    rw [IsAlgebraic.inv_iff]; exact RatFunc.transcendental_X
  have av := transcendental_iff_injective.mp trans
  have dnz : denominator A H≠0 := Finset.prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a))
  have nz : (aeval v) (denominator A H)≠0 := (map_ne_zero_iff _ av).mpr dnz
  have inj : Function.Injective (coordinates N A H) := by
    intro f g h; funext i; apply Subtype.ext; apply av
    have eq := congrFun h i
    change (aeval v) (f i : Polynomial K)/(aeval v) (denominator A H) = (aeval v) (g i : Polynomial K)/(aeval v) (denominator A H) at eq
    exact (div_left_inj' nz).mp eq
  refine ⟨inj,?_⟩
  let e := LinearEquiv.ofInjective (coordinates N A H) inj
  rw [←e.finrank_eq,Module.finrank_pi_fintype]
  simp [(degreeLTEquiv K ((A.card+1)*H+1)).finrank_eq]

private theorem mapped_inverse (u : (PowerSeries K)ˣ) :
    incl K (↑(u⁻¹):PowerSeries K)=(incl K (u:PowerSeries K))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [←map_mul,Units.inv_mul,map_one]

private theorem t_nonzero : incl K PowerSeries.X≠0 :=
  (map_ne_zero_iff (incl K) (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr PowerSeries.X_ne_zero

/--
---
conclusion: Lax641446.TowerAmbient.finite_place
---
At a finite point a, the corresponding denominator factor is exactly
the local parameter to the H. Every other factor has nonzero constant
coefficient. Removing the parameter power leaves a unit.
-/
theorem finite_place (A : Finset K) (H : ℕ) (a : K) (p : Num A H) :
    let J := incl K
    let v := J (PowerSeries.C a + PowerSeries.X)
    (J PowerSeries.X)^(if a∈A then H else 0) * value (J.comp PowerSeries.C) v A H p ∈ Set.range J := by
  let J := incl K
  let x : PowerSeries K := PowerSeries.C a+PowerSeries.X
  let t := J PowerSeries.X
  let f (c : K) : PowerSeries K := (x-PowerSeries.C c)^H
  let U := ∏ c∈A.erase a, f c
  have unit : IsUnit U := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply IsUnit.mk0; dsimp only [U]
    rw [map_prod]; apply Finset.prod_ne_zero_iff.mpr
    intro c hc
    have ne := (Finset.mem_erase.mp hc).1
    simp [f,x,sub_ne_zero.mpr ne.symm]
  let h := if a∈A then H else 0
  have split : (denominator A H).eval₂ PowerSeries.C x = PowerSeries.X^h * U := by
    simp only [denominator,eval₂_finsetProd,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C]
    change ∏ c∈A, f c=_
    by_cases mem : a∈A
    · rw [← Finset.mul_prod_erase A f mem]
      simp [h,mem,f,x,U]
    · simp [h,U,mem]
  let w := (p:Polynomial K).eval₂ PowerSeries.C x
  refine ⟨w*(↑(unit.unit⁻¹):PowerSeries K),?_⟩
  change J (w*(↑(unit.unit⁻¹):PowerSeries K))=t^h*((p:Polynomial K).eval₂ (J.comp PowerSeries.C) (J x)/(denominator A H).eval₂ (J.comp PowerSeries.C) (J x))
  rw [←Polynomial.hom_eval₂,←Polynomial.hom_eval₂,split]
  simp only [map_mul,map_pow]
  rw [mapped_inverse,unit.unit_spec]
  change J w*(J U)⁻¹=t^h*(J w/(t^h*J U))
  have nz : t≠0 := t_nonzero
  have uz : J U≠0 := (map_ne_zero_iff J (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr unit.ne_zero
  field_simp

/--
---
conclusion: Lax641446.TowerAmbient.infinity
---
Reflecting the numerator at its allowed degree clears its pole at
infinity. Each denominator factor becomes a power of 1 minus a times
the local parameter. These factors are all units.
-/
theorem infinity (A : Finset K) (H : ℕ) (p : Num A H) :
    let J := incl K
    let t := J PowerSeries.X
    t^H * value (J.comp PowerSeries.C) t⁻¹ A H p ∈ Set.range J := by
  let J := incl K
  let t := J PowerSeries.X
  let ι := J.comp PowerSeries.C
  let D := (A.card+1)*H
  let q := (p:Polynomial K)
  have deg : q.natDegree≤D := by
    have hh := Polynomial.mem_degreeLT.mp p.property
    change q.degree<(D+1:ℕ) at hh
    by_cases q0 : q=0
    · simp [q0]
    exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt q0).mpr hh)
  let U := ∏ a∈A,((1:PowerSeries K)-PowerSeries.C a*PowerSeries.X)^H
  have unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U])
  have nz : t≠0 := t_nonzero
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero nz)
  have rev := Polynomial.eval₂_reflect_mul_pow ι t⁻¹ D q deg
  rw [invOf_eq_inv,inv_inv] at rev
  let w := (q.reflect D).eval₂ PowerSeries.C PowerSeries.X
  have wp : q.eval₂ ι t⁻¹=J w*t⁻¹^D := by
    rw [←rev]; dsimp only [w]; rw [Polynomial.hom_eval₂]
  have fac (a : K) : t⁻¹-ι a=(J (1-PowerSeries.C a*PowerSeries.X))/t := by
    simp only [map_sub,map_one,map_mul,ι,RingHom.comp_apply]; change t⁻¹-J (PowerSeries.C a)=(1-J (PowerSeries.C a)*t)/t
    field_simp
  have du : (denominator A H).eval₂ ι t⁻¹=J U/t^(A.card*H) := by
    simp only [denominator,eval₂_finsetProd,eval₂_pow,eval₂_sub,eval₂_C,eval₂_X,fac,div_pow,Finset.prod_div_distrib,U,map_prod,map_pow]
    simp [pow_mul, mul_comm]
  refine ⟨w*(↑(unit.unit⁻¹):PowerSeries K),?_⟩
  change J (w*(↑(unit.unit⁻¹):PowerSeries K))=t^H*(q.eval₂ ι t⁻¹/(denominator A H).eval₂ ι t⁻¹)
  rw [wp,du,map_mul,mapped_inverse,unit.unit_spec,inv_pow,show D=H+A.card*H by dsimp [D]; ring,pow_add]
  have uz : J U≠0 := (map_ne_zero_iff J (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr unit.ne_zero
  change J w*(J U)⁻¹=t^H*((J w*(t^H*t^(A.card*H))⁻¹)/(J U/t^(A.card*H)))
  field_simp

end
end Lax641446Proofs.TowerAmbient
