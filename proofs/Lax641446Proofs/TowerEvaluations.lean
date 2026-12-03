import Lax641446.TowerEvaluations
import Mathlib.Tactic

namespace Lax641446Proofs.TowerEvaluations
open Module
open scoped TensorProduct BigOperators Classical
noncomputable section

/--
---
conclusion: Lax641446.TowerEvaluations.split
---
Two distinct evaluations are separated by some algebra element.
Subtracting a scalar and rescaling gives values 1 and 0 there.
Products of these elements realize each coordinate idempotent.
Consequently the evaluation map is onto, and equality of dimensions
makes it an isomorphism.
-/
theorem split {R T A I J : Type} [Field R] [Field T] [CommRing A] [Algebra R A] [Algebra R T]
    [Fintype I] [Fintype J] (b : Basis I R A) (φ : J → A →ₐ[R] T)
    (apart : Function.Injective φ) (size : Fintype.card I=Fintype.card J) :
    ∃ e : T ⊗[R] A ≃ₐ[T] (J → T), ∀ a i, e (1 ⊗ₜ[R] a) i = φ i a := by
  let χ (i : J) := (φ i).liftEquiv R T A T
  let g := AlgHom.pi χ
  have on_pure (i : J) (a : A) : χ i (1 ⊗ₜ[R] a) = φ i a := by simp [χ]
  have pair (i j : J) : ∃ z : T ⊗[R] A, χ i z=1 ∧ (j≠i → χ j z=0) := by
    by_cases h : j=i
    · exact ⟨1,map_one _,fun ne => (ne h).elim⟩
    have different : ∃ a, φ i a≠φ j a := by
      by_contra! eq
      exact h (apart (AlgHom.ext eq)).symm
    obtain ⟨a,ha⟩ := different
    let z : T ⊗[R] A := 1 ⊗ₜ[R] a - algebraMap T _ (φ j a)
    refine ⟨(φ i a-φ j a)⁻¹ • z,?_,fun _ => ?_⟩
    · simp only [map_smul,z,map_sub,on_pure,AlgHom.commutes,Algebra.algebraMap_self_apply,smul_eq_mul]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr ha)
    · simp only [map_smul,z,map_sub,on_pure,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self,smul_zero]
  choose w hit miss using pair
  let v (i : J) := ∏ j, w i j
  have idempotent (i k : J) : χ k (v i) = if i=k then 1 else 0 := by
    rw [show χ k (v i)=∏ j,χ k (w i j) from map_prod ..]
    split_ifs with h
    · subst k; simp only [hit,Finset.prod_const_one]
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (miss i k (Ne.symm h))
  have onto : Function.Surjective g := by
    intro y
    refine ⟨∑ i, y i • v i,funext (fun k => ?_)⟩
    change χ k (∑ i, y i • v i) = y k
    simp [map_sum,map_smul,idempotent]
  let : Module.Finite T (T ⊗[R] A) := Module.Finite.of_basis (b.baseChange T)
  have dim : Module.finrank T (T ⊗[R] A)=Module.finrank T (J → T) := by
    rw [Module.finrank_eq_card_basis (b.baseChange T),Module.finrank_pi,size]
  have inj : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=g.toLinearMap) dim).mpr onto
  exact ⟨AlgEquiv.ofBijective g ⟨inj,onto⟩,fun a i => on_pure i a⟩

end
end Lax641446Proofs.TowerEvaluations
