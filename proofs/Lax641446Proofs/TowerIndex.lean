import Lax641446.TowerIndex
import Mathlib.Data.ENat.BigOperators
import Mathlib.Tactic

namespace Lax641446Proofs.TowerIndex
open Module PowerSeries
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerIndex.quotient
---
Truncation to the first d coefficients has kernel the multiples of X to
the d and has a right inverse by zero extension. A nonzero series of
order d differs from X to the d by a unit and generates the same ideal.
-/
theorem quotient (a : PowerSeries K) (nz : a≠0) :
    Nonempty ((PowerSeries K ⧸ Ideal.span {a}) ≃ₗ[K] (Fin a.order.toNat → K)) := by
  let d := a.order.toNat
  let J : Ideal (PowerSeries K) := Ideal.span {a}
  let jet : PowerSeries K →ₗ[K] (Fin d → K) := LinearMap.pi fun i : Fin d => coeff i
  have factor : Associated ((X:PowerSeries K)^d) a := by
    refine ⟨Unit_of_divided_by_X_pow_order a,?_⟩
    rw [Unit_of_divided_by_X_pow_order_nonzero nz]
    exact X_pow_order_mul_divXPowOrder
  have ideals : J=Ideal.span {X^d} := Ideal.span_singleton_eq_span_singleton.mpr factor.symm
  have ker : J.restrictScalars K=jet.ker := by
    ext h; change h∈J ↔ jet h=0
    rw [ideals,Ideal.mem_span_singleton,X_pow_dvd_iff]
    exact ⟨fun e => funext (fun i => e i i.isLt),fun e i lt => congrFun e ⟨i,lt⟩⟩
  have onto : Function.Surjective jet := by
    intro v
    refine ⟨PowerSeries.mk (fun n => if h : n<d then v ⟨n,h⟩ else 0),?_⟩
    funext i; simp [jet,coeff_mk,i.isLt]
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans (jet.quotKerEquivOfSurjective onto)⟩

/--
---
conclusion: Lax641446.TowerIndex.index
---
Use Smith bases on the image and the ambient lattice. Changing these
bases multiplies the determinant by a unit. The quotient splits into
scalar quotients, and their dimensions add to the order of the product
of the Smith coefficients.
-/
theorem index (n : ℕ) (f : Module.End (PowerSeries K) (Fin n → PowerSeries K)) (inj : Function.Injective f) :
    Module.finrank K ((Fin n → PowerSeries K) ⧸ LinearMap.range f) = f.det.order.toNat := by
  let R := PowerSeries K
  let M := Fin n → R
  let b := Pi.basisFun R (Fin n)
  let N := LinearMap.range f
  let e : M ≃ₗ[R] N := LinearEquiv.ofInjective f inj
  have same : Module.finrank R N=Module.finrank R M := e.symm.finrank_eq
  let a := N.smithNormalFormCoeffs b same
  let v := N.smithNormalFormTopBasis b same
  let u := N.smithNormalFormBotBasis b same
  let changeBasis := v.equiv u (Equiv.refl _)
  let g := N.subtype.comp changeBasis.toLinearMap
  have atBasis (i : Fin n) : g (v i)=a i • v i := by
    change (v.equiv u (Equiv.refl _) (v i) : M)=_
    rw [v.equiv_apply,Equiv.refl_apply]; exact N.smithNormalFormBotBasis_def b same i
  have matrix : LinearMap.toMatrix v v g=Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply,atBasis,map_smul,Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one]
    by_cases eq : i=j
    · subst j; rw [Matrix.diagonal_apply_eq,Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ eq,Finsupp.single_eq_of_ne eq]
  have dig : g.det=∏ i,a i := by rw [← LinearMap.det_toMatrix v,matrix,Matrix.det_diagonal]
  have assoc : Associated f.det g.det := LinearMap.associated_det_comp_equiv N.subtype e changeBasis
  obtain ⟨unit,eu⟩ := assoc
  have od : (∏ i, a i).order=f.det.order := by
    rw [← dig,← eu,PowerSeries.order_mul,order_zero_of_unit unit.isUnit,add_zero]
  have nz (i : Fin n) : a i≠0 := N.smithNormalFormCoeffs_ne_zero b same i
  let quot (i : Fin n) := (Lax641446.TowerIndex.quotient (a i) (nz i)).some
  have finite (i : Fin n) : Module.Finite K (R ⧸ Ideal.span {a i}) := Module.Finite.of_surjective (quot i).symm.toLinearMap (quot i).symm.surjective
  have part (i : Fin n) : Module.finrank K (R ⧸ Ideal.span {a i})=(a i).order.toNat := by
    rw [(quot i).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  change Module.finrank K (M ⧸ N) = _
  rw [N.finrank_quotient_eq_sum K b same,←od,PowerSeries.order_prod,ENat.toNat_sum (fun i _ => order_eq_top.not.mpr (nz i))]
  exact Finset.sum_congr rfl (fun i _ => part i)

end
end Lax641446Proofs.TowerIndex
