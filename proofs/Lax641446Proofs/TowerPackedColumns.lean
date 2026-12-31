import Lax641446.TowerPackedColumns
import Lax641446Proofs.TowerPowerColumns
import Lax641446Proofs.TowerGlobalSpace
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPackedColumns
open Lax641446.TowerField Lax641446.TowerGroundSpace Lax641446.TowerGlobalSpace
open Lax641446.TowerCompanion Lax641446.TowerPowerColumns Lax641446.TowerPackedColumns
open Lax641446.TowerAmbient Lax641446.TowerJets Lax641446.TowerLocalBasis
open Lax641446.TowerSectionMap Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K] {r n w : ℕ}

private theorem den [CharP K 2] [IsAlgClosed K] (s : ℕ) (pos : 0<s) (H : ℕ) :
    denominator (fixed K (2^s)) H = (X^(2^s)-X)^H := by
  let r := 2^s
  let p : Polynomial K := X^r-X
  have big : 1<r := one_lt_pow₀ (by decide) pos.ne'
  have monic : p.Monic := monic_X_pow_sub (by simpa using big)
  have cast : (r:K)=0 := by simp [r,CharTwo.two_eq_zero,pos.ne']
  have sep : p.Separable := by
    simp [p,Polynomial.separable_def,Polynomial.derivative_X_pow,cast]
    exact isCoprime_one_right.neg_right
  rw [denominator,Finset.prod_pow]
  congr 1
  change (p.roots.toFinset.val.map (X - C ·)).prod = p
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots sep)]
  exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic monic).symm

private def reorder (r n w : ℕ) : Fin (r^n*w) ≃ Fin (r^n*w) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr
    ((numbering r n).symm.trans finFunctionFinEquiv) (Equiv.refl (Fin w)))).trans finProdFinEquiv

private theorem packed (N H : ℕ) (A : Finset K)
    (v : Fin (length N A H) → F) (i : Fin N) (e : Fin ((A.card+1)*H+1)) :
    (((packing N A H).symm (Lax641446.TowerDescent.extend F K _ v) i : Polynomial K).coeff e) =
    algebraMap F K (v (finProdFinEquiv (i,e))) := by
  let P := (packing N A H).symm (Lax641446.TowerDescent.extend F K _ v)
  have h := congrFun ((packing N A H).apply_symm_apply (Lax641446.TowerDescent.extend F K _ v))
    (finProdFinEquiv (i,e))
  let u : Fin N × Fin ((A.card+1)*H+1) := finProdFinEquiv.symm (finProdFinEquiv (i,e))
  change ((P u.1 : Polynomial K).coeff u.2) = _ at h
  unfold u at h
  rw [Equiv.symm_apply_apply] at h
  exact h

private theorem expanded (L : Level K r n) (H : ℕ) (A : Finset K)
    (denom : denominator A H = (X^r-X)^H)
    (x : Fin (length (r^n) A H) → F) (i : Index r n) :
    L.basis.repr (groundValue F L A H (x ∘ reorder r n ((A.card+1)*H+1))) i =
      ∑ e : Fin ((A.card+1)*H+1),
        RatFunc.C (algebraMap F K (x (finProdFinEquiv (finFunctionFinEquiv i,e)))) * scale K r H e.val := by
  let N := r^n
  let d := (A.card+1)*H+1
  let y := x ∘ reorder r n d
  let P := (packing N A H).symm (Lax641446.TowerDescent.extend F K _ y)
  let p := (P (numbering r n i) : Polynomial K)
  have deg : p.natDegree < d := by
    by_cases z : p=0
    · simp [z,d]
    exact (natDegree_lt_iff_degree_lt z).mpr (mem_degreeLT.mp (P _).2)
  have cs (e : Fin d) : p.coeff e=algebraMap F K (x (finProdFinEquiv (finFunctionFinEquiv i,e))) := by
    refine (packed N H A y (numbering r n i) e).trans ?_
    let z : Fin N × Fin d := (numbering r n i,e)
    let u : Fin N × Fin d := finProdFinEquiv.symm (finProdFinEquiv z)
    change algebraMap F K (x (finProdFinEquiv (finFunctionFinEquiv ((numbering r n).symm u.1),u.2))) = _
    simp only [u,z,Equiv.symm_apply_apply]
  have rep : L.basis.repr (groundValue F L A H y) i =
      coordinates N A H P (numbering r n i) := congrFun (L.basis.equivFun.apply_symm_apply _) i
  refine rep.trans ?_
  change p.eval₂ (algebraMap K (RatFunc K)) RatFunc.X⁻¹ /
    (denominator A H).eval₂ (algebraMap K (RatFunc K)) RatFunc.X⁻¹ = _
  rw [eval₂_eq_sum_range' _ deg,←Fin.sum_univ_eq_sum_range,Finset.sum_div,denom]
  apply Finset.sum_congr rfl
  intro e _
  rw [cs,eval₂_pow,eval₂_sub,eval₂_pow,eval₂_X]
  unfold scale
  rw [←mul_div_assoc]
  rfl

/--
---
conclusion: Lax641446.TowerPackedColumns.packing_eq
---
The polynomial whose roots are the exceptional finite points is
monic and separable. Its power gives the common denominator.
Expand every numerator by degree and reorder its coordinates by
the explicit base-r index of the tower monomial.
-/
theorem packing_eq [CharP K 2] [IsAlgClosed K] (s : ℕ) (pos : 0<s) (n H : ℕ)
    (L : Level K (2^s) n) (F : Type) [Field F] [Algebra F K] :
    let r := 2^s
    let A := fixed K r
    let w := (r+1)*H+1
    ∃ σ : Fin (length (r^n) A H) ≃ Fin (r^n*w),
      ∀ x : Fin (r^n*w) → F, sectionAt L H x = groundValue F L A H (x ∘ σ) := by
  let r := 2^s
  let A := fixed K r
  suffices aux : ∀ w, w=(A.card+1)*H+1 →
      ∃ σ : Fin (length (r^n) A H) ≃ Fin (r^n*w),
        ∀ x : Fin (r^n*w) → F, sectionAt L H x = groundValue F L A H (x ∘ σ) by
    exact aux _ (by rw [show A.card=r from (Lax641446.TowerGlobalSpace.fixed_points s pos).1])
  rintro _ rfl
  let d := (A.card+1)*H+1
  refine ⟨reorder r n d,fun x => ?_⟩
  let E : Fin (r^n*d) ≃ Index r n × Fin d :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finFunctionFinEquiv.symm (Equiv.refl _))
  let f (z : Index r n × Fin d) := (RatFunc.C (algebraMap F K (x (E.symm z))) *
    scale K r H z.2.val) • L.basis z.1
  have eq : sectionAt L H x = ∑ z, f z := by
    apply Fintype.sum_equiv E
    intro a
    simp only [f,Equiv.symm_apply_apply]
    rfl
  rw [eq,Fintype.sum_prod_type]
  conv_rhs => rw [←L.basis.sum_repr (groundValue F L A H _)]
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans ?_ (congrArg (fun z : RatFunc K => z • L.basis i) (expanded L H A (den s pos H) x i)).symm
  rw [Finset.sum_smul]
  rfl

/--
---
conclusion: Lax641446.TowerPackedColumns.image
---
Iterated Frobenius distributes over the finite sum. It fixes every
input coefficient and raises each scaled basis element to the
specified power. Taking a single basis coordinate gives a linear
combination with the original ground coefficients.
-/
theorem image [Fintype F] (L : Level K r n) (H l : ℕ) (x : Fin (r^n*w) → F) (j : Index r n) :
    let Q := (Fintype.card F)^l
    L.basis.repr ((sectionAt L H x)^Q) j =
      ∑ a, let z := decode r n w a
           RatFunc.C (algebraMap F K (x a)) *
             (scale K r H z.2.val ^ Q * L.basis.repr ((L.basis z.1)^Q) j) := by
  let Q := (Fintype.card F)^l
  let := (constants F L).toAlgebra
  let g := (FiniteField.frobeniusAlgHom F L.F)^l
  have power (z : L.F) : g z=z^Q := by
    unfold g Q
    rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]
  change L.basis.repr ((sectionAt L H x)^Q) j = _
  rw [←power,sectionAt,map_sum,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  let z := decode r n w a
  let c := RatFunc.C (algebraMap F K (x a))
  let p := scale K r H z.2.val
  have fix : c^Q=c := by
    unfold c Q
    rw [← map_pow,← map_pow,FiniteField.pow_card_pow]
  have smul : g ((c*p) • L.basis z.1) = (c*p^Q) • (L.basis z.1)^Q := by
    rw [power,Algebra.smul_def,mul_pow,←map_pow,mul_pow,fix,Algebra.smul_def]
  rw [smul,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_assoc]

end
end Lax641446Proofs.TowerPackedColumns
