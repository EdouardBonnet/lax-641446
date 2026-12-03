import Lax641446.RankMinors
import Mathlib.Tactic

namespace Lax641446Proofs.RankMinors
open Lax641446.RankMinors Lax641446.RankWalk Lax641446.MaskedParity Lax641446.PrefixLaws Lax641446.FourCalibration
open Matrix
open scoped BigOperators Classical
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

theorem last_column (M : Matrix (I ⊕ Unit) (I ⊕ Unit) K) (c : I ⊕ Unit → K) (t : K) :
    (M.updateCol (.inr ()) ((fun i => M i (.inr ()))+t • c)).det =
    M.det+t*(M.updateCol (.inr ()) c).det := by
  rw [det_updateCol_add,det_updateCol_smul]
  have self : M.updateCol (.inr ()) (fun i => M i (.inr ())) = M := by
    ext i j; cases j <;> simp
  rw [self]

/--
---
conclusion: Lax641446.RankMinors.corner
---
Linearity in the last column leaves one matrix whose last column is a unit
vector. Its block-triangular determinant is the original minor.
-/
theorem corner (A : Matrix I I K) (u v : I → K) (z t : K) :
    (border A u v (z+t)).det - (border A u v z).det = t*A.det := by
  let M := border A u v z
  let c : I ⊕ Unit → K := Sum.elim (fun _ => 0) (fun _ => 1)
  have newCol : border A u v (z+t) = M.updateCol (.inr ()) ((fun i => M i (.inr ()))+t • c) := by
    ext i j; cases i <;> cases j <;> simp [M,border,c,Matrix.fromBlocks]
  have unitCol : M.updateCol (.inr ()) c = Matrix.fromBlocks A (0 : Matrix I Unit K) (fun _ j => v j) (1 : Matrix Unit Unit K) := by
    ext i j; cases i <;> cases j <;> simp [M,border,c,Matrix.fromBlocks]
  have dt : (M.updateCol (.inr ()) c).det = A.det :=
    (congrArg Matrix.det unitCol).trans ((Matrix.det_fromBlocks_zero₁₂ A (fun (_ : Unit) j => v j) (1 : Matrix Unit Unit K)).trans (by simp))
  rw [newCol,last_column,dt]; dsimp only [M]; ring

/--
---
conclusion: Lax641446.RankMinors.affine
---
Represent the rank-one determinant as a bordered determinant with a unit
corner. Only the last column varies, so its determinant is affine even
when the base matrix is singular.
-/
theorem affine (A : Matrix I I K) (u v : I → K) :
    ∃ p : Polynomial K, p.natDegree ≤ 1 ∧ ∀ t : K, p.eval t = Matrix.det (fun i j => A i j+t*u i*v j) := by
  let M := border A 0 (-v) 1
  let c : I ⊕ Unit → K := Sum.elim u (fun _ => 0)
  let B := (M.updateCol (.inr ()) c).det
  refine ⟨Polynomial.C M.det + Polynomial.C B*Polynomial.X,
    (Polynomial.natDegree_add_le ..).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le)),?_⟩
  intro t
  let N := M.updateCol (.inr ()) ((fun i => M i (.inr ()))+t • c)
  let U : Matrix I Unit K := fun i _ => t*u i
  let V : Matrix Unit I K := fun _ j => -v j
  have form : N = Matrix.fromBlocks A U V 1 := by
    ext i j; cases i <;> cases j <;> simp [N,M,c,border,U,V,Matrix.fromBlocks]
  have schur : A-U*V=(fun i j => A i j+t*u i*v j : Matrix I I K) := by
    ext i j; change A i j-(U*V) i j = A i j+t*u i*v j
    rw [Matrix.mul_apply]; simp [U,V]
  calc
    _ = M.det+t*B := by simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,mul_comm B t]
    _ = N.det := (last_column M c t).symm
    _ = _ := by rw [form,det_fromBlocks_one₂₂,schur]

/--
---
conclusion: Lax641446.RankMinors.minor_line
---
Every positive-weight direction has an actual rank-one sampler preimage.
Restricting its two factors to the chosen row and column lists preserves
the outer-product expression, so the affine determinant identity applies.
-/
theorem minor_line {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Model P μ) {I : Type} [Fintype I] [DecidableEq I]
    (r c : I → Fin R.n × Fin R.d) (x h : P.space) (pos : 0 < P.directions.weight h) :
    ∃ p : Polynomial P.K, p.natDegree ≤ 1 ∧ ∀ t : P.K, p.eval t = minor R r c (x+t • h) := by
  have witness : ∃ (j : Fin R.m) (a b : Vec P.K R.n), R.label (rankOne R.u j a b) = h := by
    by_contra! no
    rw [R.directions] at pos
    simp [sampledLaw,mapLaw,no] at pos
  obtain ⟨j,a,e,rfl⟩ := witness
  let u (i : I) := a (r i).1 * R.u j (r i).2
  let v (k : I) := e (c k).1 * R.u j (c k).2
  obtain ⟨p,deg,eval⟩ := Lax641446.RankMinors.affine (fun i k => entry R x (r i) (c k)) u v
  refine ⟨p,deg,fun t => (eval t).trans ?_⟩
  apply congrArg Matrix.det
  ext i k
  simp [entry,map_add,map_smul,rankOne,atom,outer,u,v]
  ring

end
end Lax641446Proofs.RankMinors
