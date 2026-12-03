import Lax641446.TowerProduct
import Mathlib.Tactic

namespace Lax641446Proofs.TowerProduct
open Algebra Matrix Module
open scoped BigOperators TensorProduct Classical
noncomputable section
variable {R I : Type} [CommRing R] [Fintype I] [LinearOrder I] {S : I → Type}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] {J : I → Type} [∀ i, Fintype (J i)]

private theorem block_det [∀ i, DecidableEq (J i)] (A : ∀ i, Matrix (J i) (J i) R) :
    (blockDiagonal' A).det=∏ i, (A i).det := by
  rw [(blockTriangular_blockDiagonal' A).det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : J i ≃ {p : Sigma J // p.1=i} := {
    toFun := fun a => ⟨⟨i,a⟩,rfl⟩
    invFun := fun ⟨⟨_,v⟩,h⟩ => h ▸ v
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨k,v⟩,h⟩; cases h; rfl }
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext u v
  exact blockDiagonal'_apply_eq A i u v

private theorem multiplication (b : ∀ i, Basis (J i) R (S i)) (x : ∀ i, S i) :
    leftMulMatrix (Pi.basis b) x=blockDiagonal' (fun i => leftMulMatrix (b i) (x i)) := by
  ext ⟨i,a⟩ ⟨j,c⟩
  by_cases h : i=j
  · subst j
    simp only [leftMulMatrix_eq_repr_mul,Pi.basis_repr,Pi.basis_apply,Pi.mul_apply,
      Pi.single_eq_same,blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ h,leftMulMatrix_eq_repr_mul,Pi.basis_repr,Pi.basis_apply]
    simp only [Pi.mul_apply,Pi.single_eq_of_ne h,mul_zero,map_zero,Finsupp.zero_apply]

/--
---
conclusion: Lax641446.TowerProduct.operations
---
Multiplication by a tuple acts separately on every component. In the
union of the branch bases its matrix is block diagonal, so the trace
adds over the branches and the determinant multiplies.
-/
theorem operations {R I : Type} [CommRing R] [Fintype I] [LinearOrder I] {S : I → Type}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] {J : I → Type} [∀ i, Fintype (J i)]
    (b : ∀ i, Basis (J i) R (S i)) (x : ∀ i, S i) :
    Algebra.trace R (∀ i, S i) x = ∑ i, Algebra.trace R (S i) (x i) ∧
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  constructor
  · rw [Algebra.trace_eq_matrix_trace (Pi.basis b),multiplication,trace_blockDiagonal']
    exact Finset.sum_congr rfl (fun i _ => (Algebra.trace_eq_matrix_trace (b i) (x i)).symm)
  · rw [Algebra.norm_eq_matrix_det (Pi.basis b),multiplication,block_det]
    exact Finset.prod_congr rfl (fun i _ => (Algebra.norm_eq_matrix_det (b i) (x i)).symm)

/--
---
conclusion: Lax641446.TowerProduct.discriminant
---
Basis elements on different branches multiply to zero. Within one
branch their product contributes that branch's trace pairing, giving
the product formula for the determinant of the trace matrix.
-/
theorem discriminant [∀ i, DecidableEq (J i)] (b : ∀ i, Basis (J i) R (S i)) :
    Algebra.discr R (Pi.basis b) = ∏ i, Algebra.discr R (b i) := by
  have gram : traceMatrix R (Pi.basis b)=blockDiagonal' (fun i => traceMatrix R (b i)) := by
    ext ⟨i,a⟩ ⟨j,c⟩
    rw [traceMatrix_apply,traceForm_apply,(Lax641446.TowerProduct.operations b _).1]
    by_cases h : i=j
    · subst j
      rw [Finset.sum_eq_single i]
      · simp [traceMatrix_apply,traceForm_apply]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      apply Finset.sum_eq_zero
      intro k _
      by_cases e : k=i
      · subst k; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne e]
  rw [Algebra.discr_def,gram,block_det]
  rfl

/--
---
conclusion: Lax641446.TowerProduct.scalar_extension
---
Multiplication by a pure scalar extension is the base change of its
multiplication operator. Apply the trace identity to every product of
two basis elements and take the determinant of the resulting matrix.
-/
theorem scalar_extension {A T H : Type} [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
    [Fintype H] [DecidableEq H] (b : Basis H R A) :
    Algebra.discr T (b.baseChange T) = algebraMap R T (Algebra.discr R b) := by
  let : Module.Free R A := Module.Free.of_basis b
  let : Module.Finite R A := Module.Finite.of_basis b
  have trace_ext (x : A) : Algebra.trace T (T ⊗[R] A) (1 ⊗ₜ[R] x)=algebraMap R T (Algebra.trace R A x) := by
    have mult : LinearMap.mul T (T ⊗[R] A) (1 ⊗ₜ[R] x)=(LinearMap.mul R A x).baseChange T := by
      ext z; simp [Algebra.TensorProduct.tmul_mul_tmul]
    change LinearMap.trace T _ ((LinearMap.mul T _) _) = algebraMap R T (LinearMap.trace R _ ((LinearMap.mul R A) x))
    rw [mult,LinearMap.trace_baseChange]
  rw [Algebra.discr_def,Algebra.discr_def,RingHom.map_det]
  congr 1
  ext i j
  simp only [traceMatrix_apply,traceForm_apply,Basis.baseChange_apply,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,trace_ext]
  rfl

end
end Lax641446Proofs.TowerProduct
