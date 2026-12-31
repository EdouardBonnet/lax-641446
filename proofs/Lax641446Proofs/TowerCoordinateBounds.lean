import Lax641446.TowerCoordinateBounds
import Lax641446Proofs.TowerLocalBasis
import Lax641446Proofs.TowerIntegralCriterion
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

namespace Lax641446Proofs.TowerCoordinateBounds
open Module Matrix Lax641446.TowerIntegral Lax641446.TowerLocalBasis Lax641446.TowerCoordinateBounds
noncomputable section
open scoped Classical
variable {K A : Type} [Field K] [CommRing A] [Algebra (LaurentSeries K) A] {N : ℕ}

private theorem regular_mulVec (M : Matrix (Fin N) (Fin N) (LaurentSeries K))
    (u : Fin N → LaurentSeries K) (s : LaurentSeries K)
    (entries : ∀ i j,s*M i j∈Set.range (incl K)) (vec : ∀ i, u i∈Set.range (incl K)) :
    ∀ i, s*(M *ᵥ u) i∈Set.range (incl K) := by
  choose P hP using entries
  choose v hv using vec
  intro i
  refine ⟨∑ j,P i j*v j,?_⟩
  simp only [map_sum,map_mul,hP,hv,mulVec,dotProduct,Finset.mul_sum,mul_assoc]

/--
---
conclusion: Lax641446.TowerCoordinateBounds.sandwich
---
Write the monomials in the integral basis and scale the matrix by the
clearing power. Its entries and all its cofactors are power series.
The adjugate equals the inverse change of basis times the determinant.
The determinant of the reverse change is integral, so multiplying by
it recovers that reverse matrix with the cofactor denominator bound.
Apply both matrices to the respective coordinate vectors.
-/
theorem sandwich (b c : Basis (Fin N) (LaurentSeries K) A) (lattice : integralBasis c)
    (det : (b.toMatrix c).det∈Set.range (incl K)) (B : ℕ)
    (clear : ∀ i, regular (K:=K) ((incl K PowerSeries.X)^B • b i)) :
    (∀ x, within b 0 x → regular (K:=K) ((incl K PowerSeries.X)^B • x)) ∧
      ∀ x, regular (K:=K) x → within b ((N-1)*B) x := by
  let J := incl K
  let t := J PowerSeries.X
  let C := c.toMatrix b
  let M := b.toMatrix c
  have scale (i j : Fin N) : t^B*C i j∈Set.range J := by
    change (incl K PowerSeries.X)^B*(c.repr (b j)) i∈Set.range (incl K)
    simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul] using ((lattice _).mp (clear j) i)
  choose P hP using fun i j => scale i j
  let S : Matrix (Fin N) (Fin N) (PowerSeries K) := P
  have entries : J.mapMatrix S=t^B • C := Matrix.ext fun i j => hP i j
  have CM : C*M=1 := c.toMatrix_mul_toMatrix_flip b
  have MC : M*C=1 := b.toMatrix_mul_toMatrix_flip c
  have adj : C.adjugate=C.det • M := by
    calc C.adjugate = C.adjugate*(C*M) := by rw [CM,mul_one]
         _ = C.det • M := by rw [←mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
  have prod : M.det*C.det=1 := by rw [←Matrix.det_mul,MC,Matrix.det_one]
  have cofactor : M.det • J.mapMatrix S.adjugate=t^((N-1)*B) • M := by
    rw [J.map_adjugate,entries,Matrix.adjugate_smul,Fintype.card_fin,adj,smul_smul,smul_smul,←pow_mul]
    rw [mul_right_comm M.det,prod,one_mul,Nat.mul_comm B]
  obtain ⟨d,hd⟩ := det
  have clearM (i j : Fin N) : t^((N-1)*B)*M i j∈Set.range J := by
    refine ⟨d*S.adjugate i j,?_⟩
    rw [map_mul,hd]
    exact congrFun (congrFun cofactor i) j
  constructor
  · intro x hx
    apply (lattice _).mpr
    have hv : ∀ i,b.repr x i∈Set.range J := by simpa only [within,pow_zero,one_mul] using hx
    have res := regular_mulVec C (b.repr x) (t^B) scale hv
    rw [show C *ᵥ b.repr x=c.repr x from b.toMatrix_mulVec_repr c x] at res
    simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul] using res
  · intro x hx
    have res := regular_mulVec M (c.repr x) (t^((N-1)*B)) clearM ((lattice x).mp hx)
    rw [show M *ᵥ c.repr x=b.repr x from c.toMatrix_mulVec_repr b x] at res
    exact res
/--
---
conclusion: Lax641446.TowerCoordinateBounds.exceptional
---
At each exceptional point the integral basis has nonnegative determinant
order in the global monomials. Apply the cofactor bound to that basis.
-/
theorem exceptional [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s)
    (n : ℕ) (L : Lax641446.TowerField.Level K (2^s) n) (liftable : Lax641446.TowerField.AllowsEvaluation L)
    (a : Option K) (bad : ∀ x, a=some x → x^(2^s)=x) (B : ℕ) :
    letI := (place K a).toAlgebra
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
    (∀ i, regular (K:=K) ((incl K PowerSeries.X)^B • b i)) →
      (∀ x, within b 0 x → regular (K:=K) ((incl K PowerSeries.X)^B • x)) ∧
        ∀ x, regular (K:=K) x → within b (((2^s)^n-1)*B) x := by
  let := (place K a).toAlgebra
  let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
  change (∀ i, regular (K:=K) ((incl K PowerSeries.X)^B • b i)) → _
  intro clear
  obtain ⟨c,δ,lattice,_,_,order⟩ :=
    Lax641446.TowerLocalBasis.exceptional s positive n L liftable a bad
  have reg : (b.toMatrix c).det∈Set.range (incl K) := by
    apply (Lax641446.TowerIntegralCriterion.nonnegative _).mpr
    rw [show (b.toMatrix c).det.order=δ from order]
    exact Int.natCast_nonneg _
  exact Lax641446.TowerCoordinateBounds.sandwich b c lattice reg B clear

end
end Lax641446Proofs.TowerCoordinateBounds
