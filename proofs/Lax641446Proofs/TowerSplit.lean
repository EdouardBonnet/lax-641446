import Lax641446.TowerSplit
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace Lax641446Proofs.TowerSplit
open Polynomial Lax641446.TowerIntegral Lax641446.TowerSplit
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

/--
---
conclusion: Lax641446.TowerSplit.factor
---
Evaluation at the distinct shifted roots maps the quotient to the
product of the Laurent fields. Lagrange interpolation hits each tuple.
Both spaces have dimension r, which makes the map an isomorphism.
-/
theorem factor [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (g : LaurentSeries K) (b : PowerSeries K) :
    ∃ (y : Fin (2^s) ↪ PowerSeries K) (e : AdjoinRoot (shifted s g b) ≃ₐ[LaurentSeries K] (Fin (2^s) → LaurentSeries K)),
      ∀ i, (y i)^(2^s)+y i=b ∧ e (AdjoinRoot.root (shifted s g b)) i=incl K (y i)+g := by
  let F := LaurentSeries K
  let r := 2^s
  let p := shifted s g b
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have : CharP (LaurentSeries K) 2 := IsFractionRing.charP_of_isFractionRing (PowerSeries K) 2
  obtain ⟨y,allRoots⟩ := Lax641446.TowerSeries.split s positive b
  have law (i : Fin r) : (y i)^r+y i=b := (allRoots _).mpr ⟨i,rfl⟩
  let v (i : Fin r) := incl K (y i)+g
  have inj : Function.Injective v := fun i j e => y.injective (IsFractionRing.injective (PowerSeries K) F (add_right_cancel e))
  have root (i : Fin r) : p.eval₂ (AlgHom.id F F) (v i)=0 := by
    simp only [p,shifted,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,AlgHom.coe_toRingHom,v,add_pow_expChar_pow]
    have eq := congrArg (incl K) (law i)
    rw [map_add,map_pow] at eq
    change (incl K (y i))^r + g^r + (incl K (y i)+g) - (incl K b + g^r + g)=0
    linear_combination eq
  let φi (i : Fin r) := AdjoinRoot.liftAlgHom p (AlgHom.id F F) (v i) (root i)
  let φ : AdjoinRoot p →ₐ[F] (Fin r→F) := AlgHom.pi φi
  have onto : Function.Surjective φ := by
    intro h
    let q := Lagrange.interpolate Finset.univ v h
    refine ⟨AdjoinRoot.mk p q,?_⟩; funext i
    change (AdjoinRoot.liftAlgHom p (AlgHom.id F F) (v i) (root i)) (AdjoinRoot.mk p q) = h i
    rw [AdjoinRoot.liftAlgHom_mk]; change q.eval (v i)=h i
    exact Lagrange.eval_interpolate_at_node h inj.injOn (Finset.mem_univ _)
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have low : (X-C (incl K b+g^r+g)).natDegree<r := (natDegree_sub_le ..).trans_lt (by simpa using large)
  have degree : p.natDegree=r := by
    rw [show p=X^r+(X-C (incl K b+g^r+g)) by dsimp [p,shifted,r]; ring,natDegree_add_eq_left_of_natDegree_lt (by simpa using low),natDegree_X_pow]
  have nz : p≠0 := by intro e; simp [e] at degree; omega
  have : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis nz).finite
  have dims : Module.finrank F (AdjoinRoot p) = Module.finrank F (Fin r → F) := by
    rw [(AdjoinRoot.powerBasis nz).finrank,AdjoinRoot.powerBasis_dim,degree,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have one := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims (f:=φ.toLinearMap)).mpr onto
  refine ⟨y,AlgEquiv.ofBijective φ ⟨one,onto⟩,fun i => ⟨law i,?_⟩⟩
  exact AdjoinRoot.liftAlgHom_root p (AlgHom.id F F) (v i) (root i)

/--
---
conclusion: Lax641446.TowerSplit.integral
---
A monic equation descends to each factor by evaluation. Conversely the
product of X minus each coordinate lift is a single monic polynomial
annihilating the tuple.
-/
theorem integral (n : ℕ) (h : Fin n → LaurentSeries K) :
    IsIntegral (PowerSeries K) h ↔ ∀ i, h i ∈ Set.range (incl K) := by
  constructor
  · intro hi i
    exact (IsIntegrallyClosed.isIntegral_iff (R:=PowerSeries K)).mp (hi.map (Pi.evalAlgHom (PowerSeries K) (fun _ : Fin n => LaurentSeries K) i))
  · intro each; choose u eq using each
    let q : Polynomial (PowerSeries K) := ∏ i : Fin n, (X-C (u i))
    refine ⟨q,monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _),?_⟩
    change aeval h q=0; funext i
    rw [aeval_pi_apply₂]; change (aeval (h i)) (∏ j : Fin n, (X-C (u j)))=0
    rw [map_prod]; apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [map_sub,aeval_X,aeval_C]; exact sub_eq_zero.mpr (eq i).symm

private theorem diagonal (R : Type) [CommRing R] (n : ℕ) (h : Fin n → R) :
    Algebra.leftMulMatrix (Pi.basisFun R (Fin n)) h = Matrix.diagonal h := by
  ext i j
  by_cases same : i=j
  · subst j; simp [Algebra.leftMulMatrix_eq_repr_mul,Pi.basisFun_apply]
  · simp [Algebra.leftMulMatrix_eq_repr_mul,Pi.basisFun_apply,same]

/--
---
conclusion: Lax641446.TowerSplit.product
---
Multiplication on the product algebra is diagonal in the coordinate
idempotents, so its determinant is the product of its coordinates.
-/
theorem product (R : Type) [CommRing R] (n : ℕ) (h : Fin n → R) :
    Algebra.norm R h = ∏ i, h i := by
  rw [Algebra.norm_eq_matrix_det (Pi.basisFun R (Fin n)),diagonal,Matrix.det_diagonal]

/--
---
conclusion: Lax641446.TowerSplit.idempotents
---
Different coordinate idempotents multiply to zero, and each has trace 1.
Their trace matrix is the identity.
-/
theorem idempotents (R : Type) [CommRing R] (n : ℕ) :
    Algebra.discr R (Pi.basisFun R (Fin n)) = 1 := by
  let b := Pi.basisFun R (Fin n)
  have trace (t : Fin n→R) : Algebra.trace R (Fin n→R) t = ∑ i, t i := by
    rw [Algebra.trace_eq_matrix_trace b,show Algebra.leftMulMatrix b t=Matrix.diagonal t from diagonal R n t,Matrix.trace_diagonal]
  have eq : Algebra.traceMatrix R b=1 := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,trace]
    simp only [Pi.mul_apply,b,Pi.basisFun_apply]
    by_cases same : i=j
    · subst j; simp [Pi.single_apply]
    · simp [Pi.single_apply,same,Ne.symm same]
  rw [Algebra.discr_def,show Algebra.traceMatrix R (Pi.basisFun R (Fin n))=1 from eq,Matrix.det_one]

end
end Lax641446Proofs.TowerSplit
