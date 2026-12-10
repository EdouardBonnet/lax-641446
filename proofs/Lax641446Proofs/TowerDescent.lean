import Lax641446.TowerDescent
import Mathlib.Tactic

namespace Lax641446Proofs.TowerDescent
open Lax641446.TowerDescent Lax641446.EvaluationPencil Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def evaluate {S : Type} [Field S] {m d : ℕ} (L : Submodule S (Fin m → S)) (pivot : Fin d → Fin m) :
    L →ₗ[S] (Fin d → S) := LinearMap.pi (fun i => (LinearMap.proj (R:=S) (pivot i)).comp L.subtype)

private theorem onto {S : Type} [Field S] {m d : ℕ} (L : Submodule S (Fin m → S))
    (f : Fin d → L) (pivot : Fin d → Fin m)
    (id : ∀ i k, (f i : Fin m → S) (pivot k)=if i=k then 1 else 0) : Function.Surjective (evaluate L pivot) := by
  intro x; refine ⟨∑ i, x i • f i,?_⟩
  rw [map_sum]; funext k
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  change ∑ i, x i*(f i : Fin m → S) (pivot k)=x k
  simp [id]

/--
---
conclusion: Lax641446.TowerDescent.fixed_scalar
---
The polynomial X to the field cardinality minus X splits over the
ground field. Every root in an extension is therefore a ground scalar.
-/
theorem fixed_scalar [Fintype F] {x : K} (fix : x^(Fintype.card F)=x) : ∃ a : F, algebraMap F K a=x := by
  let p := (X : Polynomial F)^(Fintype.card F)-X
  have splits : p.Splits := Polynomial.splits_iff_card_roots.mpr (by
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]; simp)
  have nz : p≠0 := FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  apply splits.mem_range_of_isRoot nz
  simp [p,Polynomial.IsRoot,fix]

/--
---
conclusion: Lax641446.TowerDescent.dimension
---
Choose as many normalized pivot columns as the dimension. Their
evaluation is both onto and injective. Frobenius fixes each pivot
column by uniqueness of its prescribed values. Each entry therefore
lies in the finite field, and the same pivots give an isomorphism on
the ground-field vectors.
-/
theorem dimension [Fintype F] {m : ℕ} (W : Submodule K (Fin m → K))
    (stable : ∀ x∈W, (fun i => (x i)^(Fintype.card F))∈W) :
    Module.finrank F (rational F W)=Module.finrank K W := by
  let d := Module.finrank K W
  obtain ⟨f,t,id⟩ := Lax641446.EvaluationPencil.normalize W d le_rfl
  let E := evaluate W t
  have sur : Function.Surjective E := onto W f t id
  have inj : Function.Injective E := (E.injective_iff_surjective_of_finrank_eq_finrank (by simp [d])).mpr sur
  have entries (i : Fin d) (j : Fin m) : ∃ a : F, algebraMap F K a=(f i : Fin m → K) j := by
    apply Lax641446.TowerDescent.fixed_scalar
    let w : W := ⟨_,stable _ (f i).property⟩
    have eq : w=f i := inj (by
      funext k
      change ((f i : Fin m → K) (t k))^(Fintype.card F)=_
      change ((f i : Fin m → K) (t k))^(Fintype.card F)=(f i : Fin m → K) (t k)
      rw [id]; split <;> simp [Fintype.card_pos.ne'])
    exact congrArg (fun v : W => (v : Fin m → K) j) eq
  choose ground lift using entries
  let W0 := rational F W
  have extend_ground (i : Fin d) : extend F K m (ground i)=(f i : Fin m → K) := funext (lift i)
  let f0 (i : Fin d) : W0 := ⟨ground i,by change extend F K m (ground i)∈W; rw [extend_ground]; exact (f i).property⟩
  let E0 := evaluate W0 t
  have sur0 : Function.Surjective E0 := onto W0 f0 t (fun i k => by
    change ground i (t k)=_
    apply (algebraMap F K).injective
    rw [lift,id]; split <;> simp)
  let liftVec (x : W0) : W := ⟨extend F K m x.val,x.property⟩
  have inj0 : Function.Injective E0 := by
    intro x y h
    have lifted : liftVec x=liftVec y := inj (funext fun i => congrArg (algebraMap F K) (congrFun h i))
    apply Subtype.ext; funext j
    exact (algebraMap F K).injective (congrArg (fun z : W => (z:Fin m → K) j) lifted)
  simpa [W0,d] using (LinearEquiv.ofBijective E0 ⟨inj0,sur0⟩).finrank_eq

end
end Lax641446Proofs.TowerDescent
