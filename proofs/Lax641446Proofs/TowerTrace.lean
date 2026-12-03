import Lax641446.TowerTrace
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Tactic

namespace Lax641446Proofs.TowerTrace
open Algebra Matrix Module
open scoped Classical BigOperators
noncomputable section
variable {R S T I J : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem contraction (b : Basis I R S) (t : S) (i l : I) :
    ∑ k, traceMatrix R b i k * leftMulMatrix b t k l = trace R S (b i*(t*b l)) := by
  simp only [traceMatrix_apply,traceForm_apply,leftMulMatrix_eq_repr_mul]
  have linear (k : I) : trace R S (b i*b k) * b.repr (t*b l) k = trace R S (b i*(b.repr (t*b l) k • b k)) := by
    rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  simp only [linear,← map_sum,← Finset.mul_sum,b.sum_repr]

/--
---
conclusion: Lax641446.TowerTrace.composition
---
Trace transitivity factors the composed trace matrix. The first factor
has one copy of the base trace matrix per relative basis vector. The
other replaces each relative trace entry by its multiplication matrix.
The determinant of that block matrix is the norm of the relative determinant.
-/
theorem composition (b : Basis I R S) (c : Basis J S T) :
    Algebra.discr R (b.smulTower' c) = (Algebra.discr R b)^(Fintype.card J) * Algebra.norm R (Algebra.discr S c) := by
  let G := traceMatrix R b
  let M := traceMatrix S c
  let f := (leftMulMatrix b).toRingHom
  let e : I × J ≃ J × I := Equiv.prodComm _ _
  let D := (blockDiagonal (fun _ : J => G)).reindex e e
  let A := comp J J I I R (M.map f)
  have de (j k : J) (i l : I) : D (j,i) (k,l) = if j=k then G i l else 0 := rfl
  have ae (j k : J) (i l : I) : A (j,i) (k,l)=leftMulMatrix b (M j k) i l := rfl
  have factor : traceMatrix R (b.smulTower' c) = D*A := by
    ext ⟨j,i⟩ ⟨k,l⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp only [de,if_true,ae]
      rw [show (∑ z, G i z * leftMulMatrix b (M j k) z l)=_ from contraction b (M j k) i l]
      simp only [traceMatrix_apply,traceForm_apply,Module.Basis.smulTower'_apply]
      have elem : (b i • c j)*(b l • c k) = (b i*b l) • (c j*c k) := by simp only [Algebra.smul_def,map_mul]; ring
      rw [elem,← trace_trace_of_basis b c,map_smul,smul_eq_mul]
      change trace R S (b i * b l * trace S T (c j*c k))=trace R S (b i*(trace S T (c j*c k)*b l))
      congr 1; ring
    · intro m _ ne; simp [de,Ne.symm ne]
    · simp
  have ddet : D.det=(Algebra.discr R b)^(Fintype.card J) := by
    rw [show D=(blockDiagonal (fun _ : J => G)).reindex e e by rfl,det_reindex_self,det_blockDiagonal]
    simp [G,Algebra.discr_def]
  have adet : A.det=Algebra.norm R (Algebra.discr S c) := by
    rw [show A=comp J J I I R (M.map f) by rfl,← Matrix.det_det,Algebra.norm_eq_matrix_det b]; rfl
  rw [Algebra.discr_def,factor,det_mul,ddet,adet]

/--
---
conclusion: Lax641446.TowerTrace.additive
---
The derivative of the additive polynomial is 1. Its power-basis trace
determinant is the norm of 1, since characteristic 2 removes the sign.
-/
theorem additive {F : Type} [Field F] [CharP F 2] (s : ℕ) (positive : 0<s) (u : F)
    (irr : Irreducible ((Polynomial.X ^ (2^s)) + Polynomial.X - Polynomial.C u)) :
    Algebra.discr F (AdjoinRoot.powerBasis irr.ne_zero).basis = 1 := by
  let r := 2^s
  let p : Polynomial F := Polynomial.X^r+Polynomial.X-Polynomial.C u
  have : Fact (Irreducible p) := ⟨irr⟩
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  have : Module.Finite F (AdjoinRoot p) := pb.finite
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have low : (Polynomial.X-Polynomial.C u).natDegree<r := (Polynomial.natDegree_sub_le ..).trans_lt (by simpa using large)
  have lower := Polynomial.degree_lt_degree (q:=((Polynomial.X:Polynomial F)^r)) (p:=Polynomial.X-Polynomial.C u) (by simpa only [Polynomial.natDegree_X_pow] using low)
  have monic : p.Monic := by
    rw [show p=Polynomial.X^r+(Polynomial.X-Polynomial.C u) by dsimp [p]; ring]
    exact Polynomial.monic_X_pow_add (by rwa [Polynomial.degree_X_pow] at lower)
  have minimal : minpoly F pb.gen=p := AdjoinRoot.minpoly_powerBasis_gen_of_monic monic
  have cast : (r:F)=0 := by simp [r,CharTwo.two_eq_zero,positive.ne']
  have diff : p.derivative=1 := by simp [p,Polynomial.derivative_X_pow,cast]
  have sep : IsSeparable F pb.gen := by rw [IsSeparable,minimal,Polynomial.separable_iff_derivative_ne_zero irr,diff]; exact one_ne_zero
  have : Algebra.IsSeparable F (AdjoinRoot p) := (AlgEquiv.Algebra.isSeparable_iff pb.equivAdjoinSimple).mp
    ((IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F (AdjoinRoot p)).mpr sep)
  change Algebra.discr F pb.basis=1
  rw [Algebra.discr_powerBasis_eq_norm F pb,minimal,diff,CharTwo.neg_eq,one_pow,map_one,map_one,mul_one]

end
end Lax641446Proofs.TowerTrace
