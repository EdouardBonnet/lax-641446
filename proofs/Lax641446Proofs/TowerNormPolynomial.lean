import Lax641446.TowerNormPolynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ENat.BigOperators
import Mathlib.Tactic

namespace Lax641446Proofs.TowerNormPolynomial
open Lax641446.TowerIntegral Lax641446.TowerNormPolynomial Polynomial
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

private theorem residue (a : K) (p : Polynomial K) : (translate a p).constantCoeff=p.eval a :=
  (Polynomial.constantCoeff_coe _).trans (taylor_coeff_zero ..)

private theorem translated_nz (a : K) {p : Polynomial K} (nz : p≠0) : translate a p≠0 :=
  (map_ne_zero_iff (translate a) ((coe_injective K).comp (taylor_injective a))).mpr nz

/--
---
conclusion: Lax641446.TowerNormPolynomial.polynomial
---
A root of the reduced denominator cannot also be a root of the
numerator. At that point an integral expansion would express the
numerator as the product of the denominator and a power series, giving
zero constant coefficient in the numerator. The monic reduced
denominator is therefore 1.
-/
theorem polynomial [IsAlgClosed K] (f : RatFunc K) (regular : ∀ a, finitePoint a f ∈ Set.range (incl K)) :
    f=algebraMap (Polynomial K) (RatFunc K) f.num := by
  have degree : f.denom.degree=0 := by
    by_contra nd
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f.denom nd
    have cd : f.denom.eval a=0 := ha
    have cn : f.num.eval a≠0 := by
      have cop := f.isCoprime_num_denom.map (Polynomial.evalRingHom a)
      change IsCoprime (f.num.eval a) (f.denom.eval a) at cop
      rw [cd,isCoprime_zero_right] at cop; exact cop.ne_zero
    obtain ⟨h,eq⟩ := regular a
    have base (p : Polynomial K) : finitePoint a (algebraMap (Polynomial K) (RatFunc K) p)=incl K (translate a p) := by
      unfold finitePoint; exact IsFractionRing.lift_algebraMap _ p
    have den : incl K (translate a f.denom)≠0 :=
      (map_ne_zero_iff (incl K) (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr (translated_nz a f.denom_ne_zero)
    conv_rhs at eq => rw [←f.num_div_denom,map_div₀,base,base]
    have prod : h*translate a f.denom=translate a f.num :=
      IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (by rw [map_mul]; exact (eq_div_iff den).mp eq)
    have z := congrArg PowerSeries.constantCoeff prod
    rw [map_mul,residue,residue,cd,mul_zero] at z
    exact cn z.symm
  have low : f.denom.natDegree=0 := by
    rw [Polynomial.degree_eq_natDegree f.denom_ne_zero] at degree; exact_mod_cast degree
  have mon : f.denom.coeff 0=1 := by simpa [←Polynomial.coeff_natDegree,low] using f.monic_denom.leadingCoeff
  have d1 : f.denom=1 := (Polynomial.eq_C_of_natDegree_eq_zero low).trans (by rw [mon,C_1])
  calc f = algebraMap _ _ f.num / algebraMap _ (RatFunc K) f.denom := f.num_div_denom.symm
       _ = _ := by rw [d1,map_one,div_one]

/--
---
conclusion: Lax641446.TowerNormPolynomial.degree
---
The reverse polynomial has nonzero constant term. If the degree
exceeded the pole allowance, it would equal a positive power of the
uniformizer times an integral series, whose constant term vanishes.
-/
theorem degree (p : Polynomial K) (H : ℕ) (bounded : (incl K PowerSeries.X)^H*
    p.eval₂ ((incl K).comp PowerSeries.C) (incl K PowerSeries.X)⁻¹∈Set.range (incl K)) :
    p.natDegree≤H := by
  by_contra! hlt
  have nz : p≠0 := by intro h; simp [h] at hlt
  let J := incl K
  let t := J PowerSeries.X
  let ι := J.comp PowerSeries.C
  have tnz : t≠0 := (map_ne_zero_iff J (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr PowerSeries.X_ne_zero
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero tnz)
  have rev := Polynomial.eval₂_reverse_mul_pow ι t⁻¹ p
  rw [invOf_eq_inv,inv_inv] at rev
  have v : p.reverse.eval₂ ι t=J (p.reverse : PowerSeries K) := by
    rw [←Polynomial.eval₂_C_X_eq_coe,Polynomial.hom_eval₂]
  obtain ⟨a,ha⟩ := bounded
  change J a=t^H*p.eval₂ ι t⁻¹ at ha
  obtain ⟨n,hn⟩ : ∃ n, p.natDegree=H+(n+1) := ⟨p.natDegree-H-1,by omega⟩
  have eq : (p.reverse : PowerSeries K)=PowerSeries.X^(n+1)*a := by
    apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    change J (p.reverse : PowerSeries K)=J (PowerSeries.X^(n+1)*a)
    rw [map_mul,map_pow,ha,←rev,v,hn,inv_pow,pow_add t H (n+1)]
    change J (p.reverse : PowerSeries K)=t^(n+1)*(t^H*(J (p.reverse : PowerSeries K)*(t^H*t^(n+1))⁻¹))
    field_simp
  have c := congrArg PowerSeries.constantCoeff eq
  rw [Polynomial.constantCoeff_coe,coeff_zero_reverse,map_mul,map_pow,PowerSeries.constantCoeff_X,zero_pow (by omega),zero_mul] at c
  exact (Polynomial.leadingCoeff_ne_zero.mpr nz) c

/--
---
conclusion: Lax641446.TowerNormPolynomial.multiplicity
---
Factoring off the full power of X minus a gives the order of the
translated polynomial. Its product expression adds the orders of the
nonzero power series. Each zero residue contributes at least 1.
-/
theorem multiplicity (p : Polynomial K) (nz : p≠0) (a : K) (n : ℕ) (u : Fin n → PowerSeries K)
    (product : translate a p=∏ i, u i) :
    (Finset.univ.filter (fun i => (u i).constantCoeff=0)).card≤p.rootMultiplicity a := by
  let d := p.rootMultiplicity a
  obtain ⟨q,eq,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz a
  have qc : q.eval a≠0 := fun h => nd (dvd_iff_isRoot.mpr h)
  have unit : IsUnit (translate a q) := PowerSeries.isUnit_iff_constantCoeff.mpr ((residue a q) ▸ qc.isUnit)
  have atX : translate a (X-C a)=PowerSeries.X := by
    change ((taylor a (X-C a) : Polynomial K) : PowerSeries K)=_
    simp [taylor_apply]
  have value : (translate a p).order=d := by
    calc (translate a p).order = ((translate a (X-C a))^d*translate a q).order := congrArg PowerSeries.order (by rw [←map_pow,←map_mul]; exact congrArg _ eq)
         _ = _ := by rw [atX,PowerSeries.order_mul,PowerSeries.order_pow,PowerSeries.order_X,PowerSeries.order_zero_of_unit unit,add_zero,nsmul_eq_mul,mul_one]
  have unz (i : Fin n) : u i≠0 := (Finset.prod_ne_zero_iff.mp (product ▸ translated_nz a nz)) i (Finset.mem_univ i)
  have sum : ∑ i, (u i).order.toNat=d := by
    rw [product,PowerSeries.order_prod] at value
    simpa [ENat.toNat_sum (fun i _ => PowerSeries.order_eq_top.not.mpr (unz i))] using congrArg ENat.toNat value
  change _≤d
  rw [←sum,Finset.card_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr (unz i))
    have ne := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr h
    rw [←hk] at ne ⊢; simpa using Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ne)
  · exact Nat.zero_le _

end
end Lax641446Proofs.TowerNormPolynomial
