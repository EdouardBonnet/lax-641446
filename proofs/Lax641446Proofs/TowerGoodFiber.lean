import Lax641446.TowerGoodFiber
import Mathlib.Tactic

namespace Lax641446Proofs.TowerGoodFiber
open Lax641446.TowerField Lax641446.TowerInfinity Lax641446.TowerIntegral Lax641446.TowerGoodFiber
open scoped TensorProduct BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

private theorem children [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (x : PowerSeries K)
    (outside : x.constantCoeff^(2^s)+x.constantCoeff≠0) :
    ∃ w : Fin (2^s) → PowerSeries K,
      (∀ i, (incl K (w i))^(2^s)+incl K (w i)=rhs (2^s) (incl K x)) ∧
      (∀ i, (w i).constantCoeff^(2^s)+(w i).constantCoeff≠0) ∧
      Function.Injective (fun i => (w i).constantCoeff) := by
  have large : 1<2^s := one_lt_pow₀ (by decide) positive.ne'
  obtain ⟨b,eq,_,good⟩ := Lax641446.TowerPlaces.ordinary (2^s) large x outside
  obtain ⟨w,hw⟩ := Lax641446.TowerSeries.split s positive b
  have sol (i) : (w i)^(2^s)+w i=b := (hw (w i)).mpr ⟨i,rfl⟩
  refine ⟨w,fun i => ?_,fun i => good _ (sol i),?_⟩
  · rw [eq,←map_pow,←map_add,sol]
  · intro i j h
    let β := (w i).constantCoeff
    have residue : β^(2^s)+β=b.coeff 0 := by
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,β,map_pow,map_add] using
        congrArg PowerSeries.constantCoeff (sol i)
    have unique := Lax641446.TowerSeries.solution s positive b β residue
    apply w.injective
    exact unique.unique ⟨(PowerSeries.coeff_zero_eq_constantCoeff_apply _),sol i⟩
      ⟨(PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans h.symm,sol j⟩

/--
---
conclusion: Lax641446.TowerGoodFiber.tuples
---
At each good residue every root lifts to an integral series. The
constant coefficient distinguishes the children of a given branch
by uniqueness of the coefficient recursion. The older coordinates
distinguish children of different branches.
-/
theorem tuples [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (x : PowerSeries K)
    (outside : x.constantCoeff^(2^s)+x.constantCoeff≠0) :
    ∃ y, RegularTuples (2^s) n x y := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => x,fun _ => rfl,fun _ => Fin.elim0,fun _ _ => outside,fun _ _ _ => funext (fun i => i.elim0)⟩
  | succ n ih =>
    obtain ⟨y,last,steps,good,inj⟩ := ih
    choose w eq next distinct using (fun u => children s positive (y u 0) (good u 0))
    let tail (u : Points (2^s) (n+1)) : Points (2^s) n := fun i => u i.succ
    let z (u : Points (2^s) (n+1)) : Fin (n+2) → PowerSeries K := Fin.cons (w (tail u) (u 0)) (y (tail u))
    refine ⟨z,fun u => ?_,fun u i => ?_,fun u i => ?_,?_⟩
    · exact last (tail u)
    · refine Fin.cases (eq (tail u) (u 0)) (fun j => ?_) i
      simpa only [Fin.castSucc_succ,z,Fin.cons_succ] using steps (tail u) j
    · exact Fin.cases (next (tail u) (u 0)) (fun j => good (tail u) j) i
    · intro u v h
      have ht : tail u=tail v := inj (funext (fun i => congrFun h i.succ))
      have h0 := congrFun h 0
      change (w (tail u) (u 0)).constantCoeff=(w (tail v) (v 0)).constantCoeff at h0
      rw [ht] at h0
      exact funext (Fin.cases (distinct (tail v) h0) (fun i => congrFun ht i))

/--
---
conclusion: Lax641446.TowerGoodFiber.realization
---
Evaluate the global tower on each lifted tuple. Distinct residue
tuples give distinct homomorphisms. Their number equals the size
of the monomial basis, so these evaluations identify the entire
scalar extension with the product of the branch Laurent fields.
-/
theorem realization [CharP K 2] [IsAlgClosed K] [Algebra (RatFunc K) (LaurentSeries K)] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (x : PowerSeries K)
    (at_base : algebraMap (RatFunc K) (LaurentSeries K) RatFunc.X⁻¹ = incl K x)
    (outside : x.constantCoeff^(2^s)+x.constantCoeff≠0) :
    ∃ (y : Points (2^s) n → Fin (n+1) → PowerSeries K)
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] (Points (2^s) n → LaurentSeries K)),
      RegularTuples (2^s) n x y ∧ ∀ u i, e (1 ⊗ₜ[RatFunc K] L.x i) u=incl K (y u i) := by
  obtain ⟨y,hy⟩ := Lax641446.TowerGoodFiber.tuples s positive n x outside
  obtain ⟨last,eq,good,apart⟩ := hy
  choose φ base vals using fun u => liftable (LaurentSeries K) (algebraMap _ _) (fun i => incl K (y u i))
    ((congrArg (incl K) (last u)).trans at_base.symm) (eq u)
  let f (u : Points (2^s) n) : L.F →ₐ[RatFunc K] LaurentSeries K := {φ u with commutes' := base u}
  have inj : Function.Injective f := by
    intro u v h
    apply apart
    funext i
    apply congrArg PowerSeries.constantCoeff
    apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    exact (vals u i).symm.trans ((DFunLike.congr_fun h (L.x i)).trans (vals v i))
  obtain ⟨e,he⟩ := Lax641446.TowerEvaluations.split L.basis f inj rfl
  exact ⟨y,e,⟨last,eq,good,apart⟩,fun u i => (he (L.x i) u).trans (vals u i)⟩

end
end Lax641446Proofs.TowerGoodFiber
