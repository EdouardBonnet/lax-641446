import Lax641446.TowerGroundResidue
import Mathlib.Tactic

namespace Lax641446Proofs.TowerGroundResidue
open Module Lax641446.TowerField Lax641446.TowerGroundSpace Lax641446.TowerZeroCount Lax641446.TowerIntegral
open Lax641446.TowerLocalBasis Lax641446.TowerJets Lax641446.TowerGlobalSpace Lax641446.TowerAmbient
open Lax641446.TowerStability Lax641446.TowerDescent Lax641446.TowerConjugation Lax641446.TowerParameter
open scoped Classical BigOperators
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

/--
---
conclusion: Lax641446.TowerGroundResidue.rational
---
The exceptional values and the numerators with ground coefficients are
fixed by the ground-field Frobenius. Equivariance of the chart at a
ground point therefore fixes each regular coefficient expansion. Taking
its constant coefficient produces a root of X to the q minus X.
The subring of power series with ground residue is closed under the
sums and products in the monomial expansion of the section.
-/
theorem rational [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (D : Atlas F s n L) (H : ℕ)
    (x : Fin (length ((2^s)^n) (fixed k (2^s)) H) → F) (j : Positions F s n) :
    residue D (groundValue F L (fixed k (2^s)) H x) j ∈ Set.range (algebraMap F k) := by
  let r := 2^s
  let N := r^n
  let A := fixed k r
  let e := packing N A H
  let ι := algebraMap F k
  let σ := iterateFrobeniusEquiv k 2 (s+s)
  let P := e.symm (extend F k _ x)
  let J := incl k
  let a := ι j.1.val
  let B := (ι.range.comap PowerSeries.constantCoeff).map J
  have action (c : k) : σ c=c^Fintype.card F := by rw [iterateFrobeniusEquiv_def,size,pow_add,pow_two]
  have ground (c : F) : σ (ι c)=ι c := by rw [action,←map_pow,FiniteField.pow_card]
  have fixes : ∀ c∈A, σ c=c := by
    intro c hc
    have h := (Lax641446.TowerGlobalSpace.fixed_points (K:=k) s positive).2 c |>.mp hc
    rw [action,size,pow_two,pow_mul,h,h]
  have stable : twist σ P=P := by
    apply e.injective; funext i
    rw [show e (twist σ P) i=σ (e P i) from Lax641446.TowerGroundSpace.twist_entry σ P i]
    change σ (e (e.symm _) i)=e (e.symm _) i
    rw [e.apply_symm_apply]
    exact ground _
  have good : a∉A := by
    intro ha
    have outside : j.1.val^r+j.1.val≠0 := (Finset.mem_filter.mp j.1.property).2
    have h := ((Lax641446.TowerGlobalSpace.fixed_points (K:=k) s positive).2 a).mp ha
    have h' : j.1.val^r=j.1.val := ι.injective (by rw [map_pow]; exact h)
    exact outside (by rw [h',CharTwo.add_self_eq_zero])
  have rational_coeff (i : Fin N) : chart k a (coordinates N A H P i)∈B := by
    let c := coordinates N A H P i
    have hc : Lax641446.TowerConjugation.rational σ c=c :=
      (Lax641446.TowerStability.coordinate σ N A fixes H P i).trans (by rw [stable])
    have reg := Lax641446.TowerJets.finite_coefficients N A H a P i
    rw [if_neg good,pow_zero,one_mul] at reg
    obtain ⟨z,hz⟩ := reg
    change J z=chart k a c at hz
    have inter := Lax641446.TowerConjugation.charts σ (some a) c
    have aa : σ a=a := ground _
    change laurent σ (chart k a c)=chart k (σ a) (Lax641446.TowerConjugation.rational σ c) at inter
    rw [aa,hc,←hz,(Lax641446.TowerConjugation.basic σ).2.2] at inter
    have series : PowerSeries.map σ.toRingHom z=z := IsFractionRing.injective (PowerSeries k) (LaurentSeries k) inter
    have fix : z.constantCoeff^Fintype.card F=z.constantCoeff := by
      rw [←action]
      rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (PowerSeries.coeff_map σ.toRingHom 0 z).symm.trans (congrArg (PowerSeries.coeff 0) series)
    exact ⟨z,Lax641446.TowerDescent.fixed_scalar (F:=F) fix,hz⟩
  let y := groundValue F L A H x
  have belongs : D.branch j y∈B := by
    rw [←L.basis.sum_repr y,map_sum]
    apply B.sum_mem
    intro i _
    have rep : L.basis.repr y i=coordinates N A H P (numbering r n i) :=
      congrFun (L.basis.equivFun.apply_symm_apply _) i
    rw [Algebra.smul_def,map_mul,D.scalars,rep]
    apply B.mul_mem (rational_coeff _)
    rw [L.monomials,map_prod]
    apply B.prod_mem
    intro z _
    rw [map_pow]
    apply B.pow_mem
    obtain ⟨v,hv,hj⟩ := D.generators j z.castSucc
    exact ⟨v,⟨D.tuple j z.castSucc,hv.symm⟩,hj.symm⟩
  obtain ⟨z,hz,im⟩ := belongs
  change z.constantCoeff ∈ Set.range ι at hz
  change (D.branch j y).coeff 0∈Set.range ι
  rw [←im]
  change ((z:LaurentSeries k).coeff (0:ℕ))∈_
  rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hz

end
end Lax641446Proofs.TowerGroundResidue
