import Lax641446.TowerJets
import Mathlib.Tactic

namespace Lax641446Proofs.TowerJets
open Module Polynomial Lax641446.TowerField Lax641446.TowerAmbient Lax641446.TowerLocalBasis Lax641446.TowerIntegral
open Lax641446.TowerJets Lax641446.TowerParameter
open scoped Classical BigOperators TensorProduct
noncomputable section
variable {K : Type} [Field K] {r n : ℕ}

/--
---
conclusion: Lax641446.TowerJets.coefficients
---
The coordinate map in the reindexed tensor basis sends a pure tensor
to the scalar extension of its original coordinates. Multiplication by
a parameter power multiplies each of those coordinates by the same power.
-/
theorem coefficients (L : Level K r n) (A : Finset K) (H : ℕ) (P : Numerators (r^n) A H)
    (u : Option K) (d : ℕ) (i : Fin (r^n)) :
    letI := (place K u).toAlgebra
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering r n)
    b.repr (localValue L u d (fieldValue L A H P)) i =
      (incl K PowerSeries.X)^d * place K u (coordinates (r^n) A H P i) := by
  let := (place K u).toAlgebra
  let ix := numbering r n
  have rep (j) : L.basis.repr (fieldValue L A H P) j=coordinates (r^n) A H P (ix j) :=
    congrFun (L.basis.equivFun.apply_symm_apply _) j
  dsimp only [localValue]
  rw [Basis.repr_reindex_apply,map_smul,Finsupp.smul_apply,Basis.baseChange_repr_tmul,rep]
  simp [ix,Algebra.smul_def]
  rfl

private theorem constants (u : Option K) (a : K) :
    place K u (algebraMap K (RatFunc K) a)=incl K (PowerSeries.C a) := by
  cases u with
  | some x => exact (Lax641446.TowerParameter.expansions K x 0).2.1 a
  | none =>
    change ((RatFunc.C a : RatFunc K):LaurentSeries K)=_
    rw [←RatFunc.algebraMap_C]
    exact (RatFunc.coe_coe (C a)).symm.trans (congrArg (incl K) (Polynomial.coe_C a))

private theorem substitute (N : ℕ) (A : Finset K) (H : ℕ) (u : Option K) (P : Numerators N A H) (i : Fin N) :
    place K u (coordinates N A H P i)=value ((incl K).comp PowerSeries.C) (place K u RatFunc.X⁻¹) A H (P i) := by
  change place K u ((_ : Polynomial K).eval₂ _ _ / (_ : Polynomial K).eval₂ _ _) = _
  rw [map_div₀,Polynomial.hom_eval₂,Polynomial.hom_eval₂]
  have c : (place K u).comp (algebraMap K (RatFunc K))=(incl K).comp PowerSeries.C := RingHom.ext (constants u)
  rw [c]; rfl

private theorem at_finite (N : ℕ) (A : Finset K) (H : ℕ) (a : K) (P : Numerators N A H) (i : Fin N) :
    (incl K PowerSeries.X)^(if a∈A then H else 0)*place K (some a) (coordinates N A H P i)∈Set.range (incl K) := by
  rw [substitute]
  change _*value _ (chart K a RatFunc.X⁻¹) _ _ _∈_
  rw [(Lax641446.TowerParameter.expansions K a 0).1]
  exact Lax641446.TowerAmbient.finite_place A H a _

/--
---
conclusion: Lax641446.TowerJets.jets
---
The common denominator has order H at each selected finite point.
At infinity the numerator degree bound gives the same pole bound.
Multiplication by the parameter to the H therefore puts each entry
in the power series ring. Its unique preimage depends linearly on the
numerator vector because the inclusion into Laurent series is injective.
-/
theorem jets (N : ℕ) (A : Finset K) (H : ℕ) (u : Option K) (inside : ∀ a, u=some a → a∈A) :
    ∃ j : Numerators N A H →ₗ[K] (Fin N → PowerSeries K), ∀ P i,
      incl K (j P i)=(incl K PowerSeries.X)^H * place K u (coordinates N A H P i) := by
  let J := incl K
  let t := J PowerSeries.X
  let v := place K u
  have exists_entry (P : Numerators N A H) (i : Fin N) : t^H * v (coordinates N A H P i)∈Set.range J := by
    cases u with
    | some a => simpa only [if_pos (inside a rfl)] using at_finite N A H a P i
    | none =>
      have x : atInfinity K RatFunc.X=J PowerSeries.X :=
        (RatFunc.coe_X (F:=K)).trans (PowerSeries.coe_X (R:=K)).symm
      change t^H * place K none (coordinates N A H P i)∈_
      rw [substitute]
      change t^H*value _ (atInfinity K RatFunc.X⁻¹) _ _ _∈_
      rw [map_inv₀,x]; exact Lax641446.TowerAmbient.infinity A H _
  choose j hj using exists_entry
  have inj : Function.Injective J := IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
  refine ⟨{toFun := j, map_add' := ?_, map_smul' := ?_},hj⟩
  · intro P Q; funext i; apply inj
    change J (j (P+Q) i)=J (j P i+j Q i)
    simp only [hj,map_add,Pi.add_apply,mul_add]
  · intro a P; funext i; apply inj
    change J (j (a • P) i)=J (a • j P i)
    rw [hj,map_smul,Pi.smul_apply,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,hj]
    rw [show v (algebraMap K (RatFunc K) a)=J (algebraMap K (PowerSeries K) a) from constants u a]
    ring

/--
---
conclusion: Lax641446.TowerJets.ordinary
---
Outside the finite exceptional set every rational coefficient is regular.
In the split fiber the global monomials also have power-series entries.
Their sum therefore has integral entries on every branch. A finite
product of integral elements is integral over the base power-series ring.
-/
theorem ordinary [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (A : Finset K) (H : ℕ)
    (P : Numerators ((2^s)^n) A H) (a : K) (outside : a^(2^s)+a≠0) (mem : a∉A) :
    regularAt L (some a) 0 (fieldValue L A H P) := by
  let T := LaurentSeries K
  let O := PowerSeries K
  let J := incl K
  let v := chart K a
  let := v.toAlgebra
  let I := Fin n → Fin (2^s)
  let S := T ⊗[RatFunc K] L.F
  let b := L.basis.baseChange T
  let x : S := localValue L (some a) 0 (fieldValue L A H P)
  obtain ⟨_,e,base,_,_,eval⟩ := Lax641446.TowerGoodLattice.finite_place s positive n L liftable a outside
  have coord (i : I) : b.repr x i∈Set.range J := by
    let ix := numbering (2^s) n
    have c := Lax641446.TowerJets.coefficients L A H P (some a) 0 (ix i)
    change (b.reindex ix).repr x (ix i)=_ at c
    rw [b.repr_reindex_apply] at c
    simp only [ix,Equiv.symm_apply_apply,pow_zero,one_mul] at c
    rw [show b.repr x i=_ from c]
    simpa only [if_neg mem,pow_zero,one_mul] using at_finite _ A H a P (ix i)
  choose z hz using coord
  let y : I → O := ∑ i : I,z i • base i
  have maps (u : I) : e x u=J (y u) := by
    nth_rw 1 [←b.sum_repr x]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,y]
    apply Finset.sum_congr rfl
    intro i _
    rw [←hz i,show e (b i) u=J (base i u) from (congrFun (congrArg e (Basis.baseChange_apply T L.basis i)) u).trans (eval i u),map_mul]
  have integral : IsIntegral O (e x) := (Lax641446.TowerIntegralCriterion.product (fun _ : I => T) _).mpr
    (fun u => maps u ▸ (isIntegral_algebraMap (R:=O) (x:=y u)))
  have comm : e.toRingHom.comp ((algebraMap T S).comp J)=algebraMap O (I → T) := by
    apply RingHom.ext
    intro o
    exact e.commutes (J o)
  change ((algebraMap T S).comp J).IsIntegralElem x
  apply RingHom.IsIntegralElem.of_map (g:=e.toRingHom) e.injective
  exact comm.symm ▸ integral

end
end Lax641446Proofs.TowerJets
