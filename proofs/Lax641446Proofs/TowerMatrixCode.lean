import Lax641446.TowerMatrixCode
import Lax641446Proofs.TowerTupleList
import Lax641446Proofs.TowerMatrixValues
import Lax641446Proofs.TowerGroundSpace
import Lax641446Proofs.TowerEvaluationCode
import Lax641446Proofs.TowerField
import Lax641446Proofs.TowerZeroCount
import Mathlib.Tactic

namespace Lax641446Proofs.TowerMatrixCode
open Lax641446.TowerTupleList Lax641446.TowerGroundMatrix Lax641446.TowerMatrixValues
open Lax641446.TowerAlgorithmBounds Lax641446.EvaluationPencil Lax641446.TowerMatrixCode
open Lax641446.TowerGroundSpace Lax641446.TowerGlobalSpace Lax641446.TowerPackedColumns
open Lax641446.TowerZeroCount
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [DecidableEq F] {q : ℕ}

/--
---
conclusion: Lax641446.TowerMatrixCode.code
---
Descend the space at the explicit denominator window. Reorder
its coefficient vectors by the monomial and degree indices and
order the points by the recursive tuple list. The matrix test
characterizes membership and the dot products are the exact
residues. Thus the resulting code inherits both the dimension
bound and the norm certificate for quadratic products.
-/
theorem code [Fintype F] [CharP F 2] (e : Fin q ≃ F) (s : ℕ) (positive : 0<s)
    (size : Fintype.card F=(2^s)^2) (n : ℕ) (room : 2^s+1<Fintype.card F-2^s)
    (rate : ℝ) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ)) :
    let r := 2^s
    ∃ C : Submodule F (Fin (enumerate e s n).length → F), r^n≤Module.finrank F C ∧
      NormControl C rate ∧ ∀ y, y∈C ↔ ∃ x : Fin (dimension r n) → F,
        test (by positivity : 0<r) n (bound r n) x=true ∧ y=values e s n x := by
  let r := 2^s
  let H := bound r n
  let N := r^n
  let k := AlgebraicClosure F
  let A := fixed k r
  let φ := algebraMap F k
  have hr : 1<r := Nat.one_lt_pow positive.ne' (by decide)
  obtain ⟨L,hL,_⟩ := Lax641446.TowerField.evaluable k r hr n
  obtain ⟨D⟩ := Lax641446.TowerZeroCount.construct (F:=F) s positive size n L hL
  obtain ⟨W,rank,domain⟩ := TowerGroundSpace.inWindow F s positive size n L hL H (le_refl _)
  obtain ⟨num,number⟩ := Lax641446.TowerTupleList.positions e s n L D
  obtain ⟨C,dim,norm,words⟩ := TowerEvaluationCode.numbered s positive size n L hL D H W
    domain room rate budget num
  obtain ⟨σ,pack⟩ := Lax641446.TowerPackedColumns.packing_eq s positive n H L F
  have transfer (x : Fin (dimension r n) → F) :
      test (by positivity : 0<r) n H x=true ↔ x ∘ σ ∈ W := by
    rw [domain,Lax641446.TowerGroundMatrix.global_test s positive size n H L hL x,pack x]
  have evaluation (x : Fin (dimension r n) → F) (i : Positions F s n) :
      φ (values e s n x (num i)) = residue D (groundValue F L A H (x ∘ σ)) i := by
    rw [←pack x,Lax641446.TowerMatrixValues.formula s n H (width r H) L D x i]
    unfold values
    rw [number]
  refine ⟨C,rank.trans dim.ge,norm,fun y => ?_⟩
  rw [words]
  constructor
  · rintro ⟨v,hv,hy⟩
    let x : Fin (dimension r n) → F := v ∘ σ.symm
    have eq : x ∘ σ = v := funext fun i => congrArg v (σ.symm_apply_apply i)
    refine ⟨x,(transfer x).mpr (eq.symm ▸ hv),?_⟩
    funext b
    obtain ⟨i,rfl⟩ := num.surjective b
    apply φ.injective
    rw [evaluation,eq]
    exact hy i
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x ∘ σ,(transfer x).mp hx,evaluation x⟩

end Lax641446Proofs.TowerMatrixCode
