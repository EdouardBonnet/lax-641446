import Lax641446.TowerIntegral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

namespace Lax641446Proofs.TowerIntegral
open PowerSeries Lax641446.TowerLattice Lax641446.TowerIntegral
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

private theorem integral_of_span {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {r : ℕ} (b : Fin r → S) (span : ∀ y : S, ∃ u : Fin r → R, ∑ i : Fin r, b i*f (u i)=y) : f.IsIntegral := by
  let : Algebra R S := f.toAlgebra
  let s := Finset.univ.image b
  have gen (i : Fin r) : b i ∈ Submodule.span R (s:Set S) := Submodule.subset_span (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have : Module.Finite R S := Module.finite_def.mpr ⟨s,eq_top_iff.mpr (fun y _ => by
    obtain ⟨u,eq⟩ := span y; rw [←eq]; apply Submodule.sum_mem
    intro i _; have mem := (Submodule.span R (s:Set S)).smul_mem (u i) (gen i)
    rw [mul_comm]; exact mem)⟩
  exact Algebra.IsIntegral.isIntegral

/--
---
conclusion: Lax641446.TowerIntegral.local_field
---
The coordinate in degree zero recovers each substituted series. The
injective substitution therefore extends to the fraction field. Finite
generation of the target power-series ring gives integrality of its
elements, and integral closedness gives the converse in the Laurent field.
-/
theorem local_field (r : ℕ) (positive : 0<r) (z : PowerSeries K) (order : z.order=r) (hz : z.constantCoeff=0) :
    ∃ ι : LaurentSeries K →+* LaurentSeries K, Function.Injective ι ∧
      (∀ a : PowerSeries K, ι (incl K a)=incl K (parameterMap z hz a)) ∧
      ∀ y : LaurentSeries K, ((incl K).comp (parameterMap z hz)).IsIntegralElem y ↔ y∈Set.range (incl K) := by
  let σ := parameterMap z hz
  have smap (v : PowerSeries K) : σ v=v.subst z := congrFun (PowerSeries.coe_substAlgHom (R:=K) (HasSubst.of_constantCoeff_zero hz)) v
  have bij : Function.Bijective (assemble (r:=r) z) := Lax641446.TowerLattice.basis r positive z order
  let i0 : Fin r := ⟨0,positive⟩
  let put (a : PowerSeries K) : Fin r → PowerSeries K := Pi.single i0 a
  have atZero (a : PowerSeries K) : assemble z (put a)=σ a := by
    unfold assemble; rw [Finset.sum_eq_single i0]
    · simp [put,i0,smap]
    · intro i _ ne; simp only [put,Pi.single_eq_of_ne ne,← smap,map_zero,mul_zero]
    · simp
  have inj : Function.Injective σ := by
    intro a b eq; have e := bij.injective ((atZero a).trans (eq.trans (atZero b).symm))
    simpa [put] using congrFun e i0
  let g := (incl K).comp σ
  have ginj : Function.Injective g := (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp inj
  let ι : LaurentSeries K →+* LaurentSeries K := IsFractionRing.lift ginj
  refine ⟨ι,ι.injective,fun _ => IsFractionRing.lift_algebraMap ginj _,?_⟩
  have integral : σ.IsIntegral := integral_of_span σ (fun i : Fin r => X^(i:ℕ)) (fun y => by
    obtain ⟨u,eq⟩ := bij.surjective y
    exact ⟨u,by simpa only [smap,assemble] using eq⟩)
  intro y; constructor
  · intro yes
    exact (IsIntegrallyClosed.isIntegral_iff (R:=PowerSeries K)).mp (RingHom.IsIntegralElem.of_comp (f:=σ) (g:=incl K) yes)
  · rintro ⟨w,rfl⟩; exact (integral w).map (incl K)

end
end Lax641446Proofs.TowerIntegral
