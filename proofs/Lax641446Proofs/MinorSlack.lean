import Lax641446.MinorSlack
import Mathlib.Tactic

namespace Lax641446Proofs.MinorSlack
open Lax641446.MinorSlack Matrix
open scoped BigOperators Classical
noncomputable section
variable {I K : Type} [Field K] [DecidableEq I]

def enumeration (s : Finset I) : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm

def pm (s : Finset I) : Minor I :=
  let e := (enumeration s).toEmbedding.trans (Function.Embedding.subtype _)
  ⟨s.card,e,e⟩

theorem pm_eval (s : Finset I) (A : Mat I K) : (pm s).eval A = principal s A :=
  Matrix.det_submatrix_equiv_self (enumeration s) (fun (i j : s) => A i j)

omit [DecidableEq I] in
theorem gen (g : Form I) (M N : Minor I) :
    (fun A : Mat I K => g.eval A*M.eval A*N.eval A) ∈ residual I K :=
  Submodule.subset_span ⟨g,M,N,rfl⟩

theorem row_expansion (i : I) (s : Finset I) (fresh : i∉s) :
    ∃ (J : Fin s.card → I) (M : Fin s.card → Minor I) (sign : Fin s.card → K),
      (∀ j, i ≠ J j) ∧ ∀ A : Mat I K,
      principal (insert i s) A = A i i * principal s A + ∑ j, sign j*A i (J j)*(M j).eval A := by
  let t := enumeration s
  let e : Fin (s.card+1) ≃ (insert i s : Finset I) :=
    ((finSuccEquiv _).trans (Equiv.optionCongr t)).trans (Finset.subtypeInsertEquivOption fresh).symm
  let emb := e.toEmbedding.trans (Function.Embedding.subtype _)
  have first : emb 0 = i := rfl
  have rest (j : Fin s.card) : emb j.succ = (t j:I) := by
    simp [emb,e,Finset.subtypeInsertEquivOption]
  let J (j : Fin s.card) := emb j.succ
  let M (j : Fin s.card) : Minor I := ⟨s.card,(Fin.succEmb _).trans emb,j.succ.succAboveEmb.trans emb⟩
  refine ⟨J,M,fun j => (-1:K)^(j.succ:ℕ),fun j eq => fresh (by simpa only [eq,J,rest] using (t j).property),?_⟩
  intro A
  let B : Mat (Fin (s.card+1)) K := fun k l => A (emb k) (emb l)
  have reindex : B.det = principal (insert i s) A :=
    Matrix.det_submatrix_equiv_self e (fun (a b : (insert i s : Finset I)) => A a b)
  have small : (B.submatrix Fin.succ (0 : Fin (s.card+1)).succAbove).det = principal s A := by
    rw [← pm_eval]; apply congrArg Matrix.det
    ext k l
    change A (emb k.succ) (emb ((0:Fin (s.card+1)).succAbove l)) = A (t k) (t l)
    rw [Fin.zero_succAbove,rest,rest]
  rw [← reindex,Matrix.det_succ_row_zero,Fin.sum_univ_succ,small]
  simp only [Fin.val_zero,pow_zero,one_mul,B,first]; rfl

def rem (i : I) (s : Finset I) (A : Mat I K) := principal (insert i s) A - A i i*principal s A

theorem residual_row (i : I) (s : Finset I) (fresh : i∉s) (N : Minor I) (flag : Bool) :
    (fun A : Mat I K => rem i s A*N.eval A*(if flag then A i i-1 else 1)) ∈ residual I K := by
  obtain ⟨J,M,c,ne,eq⟩ := row_expansion (K:=K) i s fresh
  let g (j : Fin s.card) := if flag then Form.offDiag i (J j) (ne j) else Form.off i (J j) (ne j)
  let term (j : Fin s.card) := fun A : Mat I K => (g j).eval A*(M j).eval A*N.eval A
  have mem := (residual I K).sum_mem (t:=Finset.univ) (fun j _ => (residual I K).smul_mem (c j) (gen (g j) (M j) N))
  change ∑ j, c j • term j ∈ residual I K at mem
  convert mem using 1
  funext A
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rem,eq A,add_sub_cancel_left,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  cases flag <;> simp [term,g,Form.eval] <;> ring

/--
---
conclusion: Lax641446.MinorSlack.reduce
---
Remove each entry of the second index set. When the entry is absent from
the first set, move it there. When already present, expand the repeated
diagonal factor to expose its Boolean residual. Row expansion supplies
the remaining off-diagonal residuals.
-/
theorem reduce (s t : Finset I) :
    (fun A : Mat I K => principal s A*principal t A - principal (s∪t) A) ∈ residual I K := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have one (A : Mat I K) : principal ∅ A=1 := Matrix.det_isEmpty
    convert (residual I K).zero_mem using 1
    funext A; simp only [one,mul_one,Finset.union_empty,sub_self,Pi.zero_apply]
  | @insert i t fresh ih =>
    have rowT := residual_row (K:=K) i t fresh (pm s) false
    simp only [Bool.false_eq_true,ite_false,mul_one,pm_eval] at rowT
    by_cases used : i∈s
    · let v := s.erase i
      have missing : i∉v := Finset.notMem_erase _ _
      have restores : insert i v=s := Finset.insert_erase used
      have rowS := residual_row (K:=K) i v missing (pm t) true
      simp only [ite_true,pm_eval] at rowS
      have bool := gen (K:=K) (Form.boolean i) (pm v) (pm t)
      simp only [Form.eval,pm_eval] at bool
      have mem := (residual I K).add_mem ((residual I K).add_mem rowT rowS) ((residual I K).add_mem bool (ih s))
      convert mem using 1
      funext A
      simp only [Pi.add_apply,rem,restores,Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left t used)]
      ring
    · have rowS := residual_row (K:=K) i s used (pm t) false
      simp only [Bool.false_eq_true,ite_false,mul_one,pm_eval] at rowS
      have mem := (residual I K).add_mem ((residual I K).sub_mem rowT rowS) (ih (insert i s))
      convert mem using 1
      funext A; simp only [Pi.add_apply,Pi.sub_apply,rem,Finset.union_insert,Finset.insert_union]; ring

theorem diag (s S : Finset I) : principal s (Lax641446.MinorSlack.diagonal S : Mat I K) =
    (if s ⊆ S then 1 else 0) := by
  have eq : (fun (i j : s) => (Lax641446.MinorSlack.diagonal S : Mat I K) i j) =
      Matrix.diagonal (fun i : s => if (i:I)∈S then (1:K) else 0) := by
    ext i j; by_cases same : i=j
    · subst j; simp [Lax641446.MinorSlack.diagonal]
    · have ne : (i:I) ≠ (j:I) := fun e => same (Subtype.ext e)
      simp [Lax641446.MinorSlack.diagonal,ne,same]
  unfold principal; rw [eq]
  refine (Matrix.det_diagonal (d:=fun i : s => if (i:I)∈S then (1:K) else 0)).trans ?_
  by_cases incl : s ⊆ S
  · simp [incl,fun (i : s) => incl i.property]
  · obtain ⟨j,hj,miss⟩ := Finset.not_subset.mp incl
    rw [if_neg incl]; apply Finset.prod_eq_zero (Finset.mem_univ (⟨j,hj⟩ : s)); simp [miss]

theorem subset_sums_zero (coeff : Finset I → K) (total : ∀ s : Finset I, ∑ t ∈ s.powerset, coeff t = 0)
    (s : Finset I) : coeff s=0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
    have eq := total s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Finset.Subset.rfl)] at eq
    have zero : ∑ v ∈ s.powerset.erase s, coeff v = 0 := Finset.sum_eq_zero (fun v hv =>
      ih v (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hv).2,(Finset.mem_erase.mp hv).1⟩))
    simpa [zero] using eq

/--
---
conclusion: Lax641446.MinorSlack.interpolate
---
The table operator sums coefficients over subsets. Its kernel vanishes by
induction on cardinality, so this finite-dimensional endomorphism is onto.
On an indicator diagonal a principal minor is exactly the subset indicator.
-/
theorem interpolate [Fintype I] (table : Finset I → K) :
    ∃ c : Finset I → K, ∀ S, ∑ s, c s * principal s (Lax641446.MinorSlack.diagonal S) = table S := by
  let L : (Finset I → K) →ₗ[K] (Finset I → K) := {
    toFun := fun c s => ∑ t ∈ s.powerset, c t
    map_add' := by intro c d; funext s; simp [Finset.sum_add_distrib]
    map_smul' := by intro a c; funext s; simp [Finset.mul_sum] }
  have inj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp; apply LinearMap.ker_eq_bot'.mpr
    intro c zero; funext s; exact subset_sums_zero c (fun t => congrFun zero t) s
  obtain ⟨c,eq⟩ := LinearMap.surjective_of_injective inj table
  refine ⟨c,fun S => ?_⟩
  have subsets : S.powerset=Finset.univ.filter (fun s : Finset I => s⊆S) := by ext; simp
  simpa only [diag, mul_ite, mul_one, mul_zero, L, LinearMap.coe_mk, AddHom.coe_mk, subsets, Finset.sum_filter]
    using congrFun eq S

/--
---
conclusion: Lax641446.MinorSlack.slack
---
Group each reduced coefficient by the union of its two original index
sets. Evaluation at the indicator diagonal of S sums precisely the
coefficients indexed by subsets of S. Induction forces all coefficients
to vanish, leaving only the three permitted residual forms.
-/
theorem slack [Fintype I] {J : Type} [Fintype J] (c : J → K) (u v : J → Finset I)
    (vanish : ∀ S : Finset I, ∑ j, c j*principal (u j) (Lax641446.MinorSlack.diagonal S)*
      principal (v j) (Lax641446.MinorSlack.diagonal S) = 0) :
    (fun A : Mat I K => ∑ j, c j*principal (u j) A*principal (v j) A) ∈ residual I K := by
  let U (j : J) := u j ∪ v j
  let coeff (s : Finset I) := ∑ j, if U j=s then c j else 0
  have group (g : Finset I → K) : (∑ j, c j*g (U j))=∑ s, coeff s*g s := by
    simp only [coeff,Finset.sum_mul]; rw [Finset.sum_comm (s:=Finset.univ (α:=Finset I)) (t:=Finset.univ (α:=J))]
    apply Finset.sum_congr rfl; intro j _; simp [ite_mul]
  have total (S : Finset I) : ∑ s ∈ S.powerset, coeff s = 0 := by
    have eq := group (fun s => if s⊆S then 1 else 0)
    have clean : (∑ j, c j*(if U j⊆S then 1 else 0))=0 := by
      refine Eq.trans ?_ (vanish S); apply Finset.sum_congr rfl; intro j _
      by_cases a : u j⊆S <;> by_cases b : v j⊆S <;> simp [U,diag,Finset.union_subset_iff,a,b]
    rw [clean] at eq
    have sets : S.powerset = Finset.univ.filter (fun s : Finset I => s⊆S) := by ext; simp
    simpa [sets,Finset.sum_filter,mul_ite] using eq.symm
  have all := subset_sums_zero coeff total
  have canon (A : Mat I K) : ∑ j, c j*principal (U j) A = 0 := by
    rw [group (fun s => principal s A)]; simp [all]
  have member := (residual I K).sum_mem (t:=Finset.univ) (fun j _ =>
    (residual I K).smul_mem (c j) (Lax641446.MinorSlack.reduce (K:=K) (u j) (v j)))
  convert member using 1; funext A
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← mul_assoc]
  change _ = _ - ∑ j, c j * principal (U j) A
  rw [canon,sub_zero]

end
end Lax641446Proofs.MinorSlack
