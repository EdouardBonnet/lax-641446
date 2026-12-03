import Lax641446.TowerGoodLattice
import Mathlib.Tactic

namespace Lax641446Proofs.TowerGoodLattice
open Lax641446.TowerField Lax641446.TowerGoodFiber Lax641446.TowerIntegral Lax641446.TowerParameter
open Module Matrix
open scoped TensorProduct BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

private theorem integral_columns {O T I : Type} [CommRing O] [Field T] [Fintype I] [DecidableEq I]
    (ι : O →+* T) (inj : Function.Injective ι) (M : Matrix I I O)
    (d : Algebra.discr T (fun i j => ι (M j i))=1) :
    ∃ b : Basis I O (I → O), ∀ i j, b i j=M j i := by
  have tr (x : I → T) : Algebra.trace T (I → T) x=∑ k,x k := by
    rw [Algebra.trace_eq_matrix_trace (Pi.basisFun T I),Matrix.trace]
    apply Finset.sum_congr rfl
    intro k _
    change Algebra.leftMulMatrix _ x k k=x k
    simp [Algebra.leftMulMatrix_eq_repr_mul,Pi.basisFun_apply]
  let Q := M.map ι
  have gram : Algebra.traceMatrix T (fun i j => ι (M j i))=Q.transpose*Q := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,tr,Matrix.mul_apply]
    rfl
  rw [Algebra.discr_def,gram,Matrix.det_mul,Matrix.det_transpose] at d
  have unit : IsUnit M.det := isUnit_iff_exists_inv.mpr ⟨M.det,inj (by
    rw [map_mul,map_one,ι.map_det]; exact d)⟩
  let std := Pi.basisFun O I
  refine ⟨std.map (M.toLinearEquiv std unit),fun i j => ?_⟩
  rw [Basis.map_apply,Matrix.toLinearEquiv_apply,Matrix.toLin_self]
  simp [std,Pi.basisFun_apply,Pi.single_apply]

private theorem unit_discr_after_split {R T B I : Type} [Field R] [Field T] [Field B] [Algebra R B]
    [Algebra R T] [Fintype I] [DecidableEq I] (b : Module.Basis I R B) (d : Algebra.discr R b=1)
    (e : T ⊗[R] B ≃ₐ[T] (I → T)) :
    Algebra.discr T (e ∘ b.baseChange T)=1 := by
  calc Algebra.discr T (e ∘ b.baseChange T) = Algebra.discr T (b.baseChange T) :=
         (Algebra.discr_eq_discr_of_algEquiv (b.baseChange T) e).symm
       _ = algebraMap R T (Algebra.discr R b) := Lax641446.TowerProduct.scalar_extension b
       _ = 1 := (congrArg (algebraMap R T) d).trans (map_one _)

set_option maxHeartbeats 800000 in
/--
---
conclusion: Lax641446.TowerGoodLattice.finite_place
---
The finite chart evaluates every generator in the power series ring,
so every monomial has integral columns on the full split fiber. The
discriminant of the monomial basis stays 1 after scalar extension.
Its trace matrix on the product is the transpose of the evaluation
matrix times that matrix. Hence the determinant of the integral
matrix is a unit, and its columns form the required integral basis.
-/
theorem finite_place [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (a : K) (outside : a^(2^s)+a≠0) :
    letI := (chart K a).toAlgebra
    let x : PowerSeries K := PowerSeries.C a + PowerSeries.X
    let I := Points (2^s) n
    ∃ (y : I → Fin (n+1) → PowerSeries K)
      (e : LaurentSeries K ⊗[RatFunc K] L.F ≃ₐ[LaurentSeries K] (I → LaurentSeries K))
      (b : Module.Basis I (PowerSeries K) (I → PowerSeries K)),
      RegularTuples (2^s) n x y ∧ (∀ u i, e (1 ⊗ₜ[RatFunc K] L.x i) u=incl K (y u i)) ∧
      ∀ u v, e (1 ⊗ₜ[RatFunc K] L.basis u) v=incl K (b u v) := by
  let _ := (chart K a).toAlgebra
  let x : PowerSeries K := PowerSeries.C a+PowerSeries.X
  let I := Points (2^s) n
  have base : algebraMap (RatFunc K) (LaurentSeries K) RatFunc.X⁻¹=incl K x :=
    (Lax641446.TowerParameter.expansions K a 0).1
  obtain ⟨y,e,hy,values⟩ := Lax641446.TowerGoodFiber.realization s positive n L liftable x base
    (by simpa [x] using outside)
  let M : Matrix I I (PowerSeries K) := fun v u => ∏ i : Fin n,(y v i.castSucc)^(u i:ℕ)
  let j : L.F →+* LaurentSeries K ⊗[RatFunc K] L.F := Algebra.TensorProduct.includeRight.toRingHom
  have cols (u v : I) : e (1 ⊗ₜ[RatFunc K] L.basis u) v=incl K (M v u) := by
    change e (j (L.basis u)) v=_
    rw [L.monomials]
    simp only [map_prod,map_pow,Finset.prod_apply,Pi.pow_apply,M]
    exact Finset.prod_congr rfl (fun i _ => congrArg (fun z : LaurentSeries K => z^(u i:ℕ)) (values v i.castSucc))
  have disc : Algebra.discr (LaurentSeries K) (fun u v => incl K (M v u))=1 := by
    let B := L.basis.baseChange (LaurentSeries K)
    have eq : (fun u v => incl K (M v u))=e ∘ B := by
      funext u v
      exact (cols u v).symm.trans (by simp [B])
    exact (congrArg (Algebra.discr (LaurentSeries K)) eq).trans
      (unit_discr_after_split L.basis (L.trace_one s positive rfl) e)
  obtain ⟨b,hb⟩ := integral_columns (incl K) (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) M disc
  exact ⟨y,e,b,hy,values,fun u v => (cols u v).trans (congrArg (incl K) (hb u v).symm)⟩

end
end Lax641446Proofs.TowerGoodLattice
