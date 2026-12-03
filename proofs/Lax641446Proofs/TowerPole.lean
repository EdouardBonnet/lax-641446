import Lax641446.TowerPole
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPole
open Polynomial Lax641446.TowerPole
noncomputable section
variable {K : Type} [Field K]

private theorem shape (a : PowerSeries K) (r : ℕ) (large : 1<r) :
    (reciprocal a r).Monic ∧ (reciprocal a r).natDegree=r := by
  have low : (C a * X^(r-1) + C a).natDegree < r :=
    (natDegree_add_le ..).trans_lt (max_lt ((natDegree_C_mul_X_pow_le ..).trans_lt (by omega)) (by simpa using (show 0<r by omega)))
  have lt : (C a * X^(r-1) + C a).natDegree < ((X:Polynomial (PowerSeries K))^r).natDegree := by rwa [natDegree_X_pow]
  have degree := degree_lt_degree lt
  rw [degree_X_pow] at degree
  refine ⟨monic_X_pow_sub degree,?_⟩
  unfold reciprocal
  rw [natDegree_sub_eq_left_of_natDegree_lt lt,natDegree_X_pow]

/--
---
conclusion: Lax641446.TowerPole.eisenstein
---
The coefficients below the leading term are multiples of the reciprocal
a. Its constant term is minus a, with nonzero coefficient at degree 1
in the uniformizer, so the square of the uniformizer cannot divide it.
-/
theorem eisenstein (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    (reciprocal a r).IsEisensteinAt (Ideal.span {PowerSeries.X}) := by
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  have prime : I.IsPrime := PowerSeries.span_X_isPrime
  have coeffs := (PowerSeries.order_eq_nat (n:=1)).mp order
  have divisible : a∈I := Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeffs.2 0 (by decide)))
  have notSquare : a∉I^2 := by
    rw [show I=Ideal.span {PowerSeries.X} by rfl,Ideal.span_singleton_pow,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
    exact fun h => coeffs.1 (h 1 (by decide))
  obtain ⟨monic,deg⟩ := shape a r large
  apply monic.isEisensteinAt_of_mem_of_notMem prime.ne_top
  · intro n below
    rw [deg] at below
    simp only [reciprocal,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C]
    rw [if_neg (by omega : n≠r),zero_sub,Ideal.neg_mem_iff]
    apply I.add_mem (I.mul_mem_right _ divisible)
    split <;> first | exact divisible | exact I.zero_mem
  · simpa [reciprocal,coeff_X_pow,coeff_C_mul,show 0≠r by omega,show 0≠r-1 by omega,Ideal.neg_mem_iff] using notSquare

/--
---
conclusion: Lax641446.TowerPole.reciprocal_data
---
The reciprocal polynomial has leading coefficient 1 and degree r.
Gauss's lemma transfers Eisenstein irreducibility to the Laurent field.
-/
theorem reciprocal_data (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    (reciprocal a r).Monic ∧ (reciprocal a r).natDegree=r ∧ Irreducible (localPolynomial a r) := by
  obtain ⟨monic,degree⟩ := shape a r large
  refine ⟨monic,degree,monic.irreducible_iff_irreducible_map_fraction_map.mp ?_⟩
  exact (Lax641446.TowerPole.eisenstein a order r large).irreducible PowerSeries.span_X_isPrime monic.isPrimitive (by omega)

private theorem unit_of_reverse {F : Type*} [Field F] {f : Polynomial F}
    (constant : f.coeff 0 ≠ 0) (unit : IsUnit f.reverse) : IsUnit f := by
  have degree := natDegree_eq_zero_of_isUnit unit
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr constant),Nat.sub_zero] at degree
  rw [eq_C_of_natDegree_eq_zero degree]
  exact isUnit_C.mpr constant.isUnit

private theorem from_reverse {F : Type*} [Field F] {f : Polynomial F}
    (constant : f.coeff 0 ≠ 0) (positive : 0<f.natDegree) (irr : Irreducible f.reverse) : Irreducible f := by
  refine ⟨not_isUnit_of_natDegree_pos _ positive,?_⟩
  intro g h eq
  have d : g.coeff 0*h.coeff 0 ≠ 0 := by simpa [eq,coeff_mul] using constant
  rw [eq,reverse_mul_of_domain] at irr
  exact (of_irreducible_mul irr).imp (unit_of_reverse (left_ne_zero_of_mul d)) (unit_of_reverse (right_ne_zero_of_mul d))

/--
---
conclusion: Lax641446.TowerPole.irreducible
---
Gauss's lemma carries the reciprocal Eisenstein polynomial to the
fraction field. The reverse of the original polynomial is a nonzero
constant multiple of this polynomial. Its nonzero constant term keeps
the degrees of both factors unchanged on reversal.
-/
theorem irreducible (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    Irreducible (X^r + X - C ((algebraMap (PowerSeries K) (LaurentSeries K) a)⁻¹)) := by
  let A := algebraMap (PowerSeries K) (LaurentSeries K)
  let t := A a
  have nonzero : t≠0 := by
    intro h
    have eq : a=0 := IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero A).symm)
    simp [eq] at order
  have irr : Irreducible ((reciprocal a r).map A) := (Lax641446.TowerPole.reciprocal_data a order r large).2.2
  let f : Polynomial (LaurentSeries K) := X^r + X - C t⁻¹
  have degree : f.natDegree=r := by
    have low : (X - C t⁻¹).natDegree<r := (natDegree_sub_le ..).trans_lt (by simpa using large)
    rw [show f=X^r+(X-C t⁻¹) by dsimp [f]; ring, natDegree_add_eq_left_of_natDegree_lt (by simpa using low),natDegree_X_pow]
  have rc : f.coeff 0 ≠ 0 := by simp [f,coeff_X_pow,show 0≠r by omega, nonzero]
  apply from_reverse (f:=f) rc (by omega)
  have rev : f.reverse = C (-t⁻¹) * (reciprocal a r).map A := by
    rw [Polynomial.reverse,degree,show f=X^r+X-C t⁻¹ by rfl,reflect_sub,reflect_add,reflect_monomial,reflect_C]
    rw [show reflect r (X:Polynomial (LaurentSeries K))=X^(r-1) by
      rw [← pow_one (X:Polynomial (LaurentSeries K)),reflect_monomial,revAt_le (by omega),pow_one]]
    simp only [revAt_le (le_refl r),Nat.sub_self,pow_zero,reciprocal,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]
    have tprod : C t⁻¹ * C t = (1:Polynomial (LaurentSeries K)) := by rw [← C_mul,inv_mul_cancel₀ nonzero,C_1]
    change 1+X^(r-1)-C t⁻¹*X^r = C (-t⁻¹) * (X^r-(C t*X^(r-1)+C t))
    rw [map_neg]
    linear_combination -(X^(r-1)+1)*tprod
  rw [rev]
  exact (irreducible_isUnit_mul (isUnit_C.mpr (neg_ne_zero.mpr (inv_ne_zero nonzero)).isUnit)).mpr irr

/--
---
conclusion: Lax641446.TowerPole.parameter
---
Invert the series a under composition and substitute the quotient of
w to the r by the unit 1 plus w to the r minus 1. Substitution by a
and by its inverse both preserve the lower order bound, giving exact
order r for the resulting parameter.
-/
theorem parameter (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ z : PowerSeries K, z.order=r ∧
      a.subst z * (1+PowerSeries.X^(r-1)) = PowerSeries.X^r := by
  have coeffs := (PowerSeries.order_eq_nat (n:=1)).mp order
  have zero : a.constantCoeff=0 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeffs.2 0 (by decide)
  let inv := a.substInvOfIsUnit coeffs.1.isUnit
  have invZero : inv.constantCoeff=0 := a.constantCoeff_substInvOfIsUnit _
  have inverse : a.subst inv=PowerSeries.X := a.subst_substInvOfIsUnit_right zero _
  let D : PowerSeries K := 1+PowerSeries.X^(r-1)
  have unit : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [D,show r-1≠0 by omega])
  let v : PowerSeries K := PowerSeries.X^r * (↑unit.unit⁻¹ : PowerSeries K)
  have vOrder : v.order=r := by simp only [v,PowerSeries.order_mul,PowerSeries.order_X_pow,PowerSeries.order_zero_of_unit (Units.isUnit _),add_zero]
  have vZero : v.constantCoeff=0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp (by rw [vOrder]; exact_mod_cast (show r≠0 by omega))
  let z : PowerSeries K := inv.subst v
  have sub : a.subst z=v := by
    dsimp only [z]; rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero invZero) (PowerSeries.HasSubst.of_constantCoeff_zero vZero),inverse,PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero vZero)]
  have le : v.order≤z.order := PowerSeries.le_order_subst_right' vZero invZero
  have zZero : z.constantCoeff=0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp (by
    intro e
    rw [e,vOrder] at le
    have h : r=0 := by simpa using le
    omega)
  have ge : z.order≤v.order := sub ▸ PowerSeries.le_order_subst_right' zZero zero
  refine ⟨z,(le_antisymm ge le).trans vOrder,?_⟩
  change a.subst z * D = _
  rw [sub,show D=↑unit.unit by rfl]
  simp [v,mul_assoc]

end
end Lax641446Proofs.TowerPole
