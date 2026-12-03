import Lax641446.BankAffinity
import Lax641446Proofs.CleanRelations
import Mathlib.Tactic

namespace Lax641446Proofs.BankAffinity
open Lax641446.BankAffinity Lax641446.LineSupport Lax641446.ExteriorSelection
open Lax641446.FourCalibration Lax641446.CleanRelations Lax641446Proofs.CleanRelations
open Lax641446Proofs.FourCalibration Lax641446Proofs.PrefixLaws
open scoped BigOperators Classical
noncomputable section

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V] [Module K V]

omit [Fintype V] [Fintype K] in
theorem along_diff {H : Finset V} {d : ℕ} {f : V → K} (lines : Along H d f) (v : V) :
    Along H d (diff f v) := by
  intro x h good; obtain ⟨p,dp,ep⟩ := lines (x+v) h good; obtain ⟨q,dq,eq⟩ := lines x h good
  exact ⟨p-q,(Polynomial.natDegree_sub_le ..).trans (max_le dp dq),fun a => by
    simp only [Polynomial.eval_sub,ep,eq,diff,add_right_comm x v]⟩

omit [Fintype V] [Fintype K] in
theorem along_scalar {H : Finset V} {d : ℕ} {f : V → K} (lines : Along H d f) (a : K) (v : V) :
    Along H d (scalarError f a v) := by
  intro x h good
  obtain ⟨p,dp,ep⟩ := along_diff lines (a • v) x h good
  obtain ⟨q,dq,eq⟩ := along_diff lines v x h good
  exact ⟨p-Polynomial.C a*q,(Polynomial.natDegree_sub_le ..).trans (max_le dp ((Polynomial.natDegree_C_mul_le ..).trans dq)),fun s => by
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,ep,eq,scalarError]⟩

theorem gap {D : Law V} {H : Finset V} {ρ μ : ℝ} (geo : Geometry (K:=K) D H ρ μ)
    {f : V → K} {d : ℕ} (lines : Along H d f) (deg : d ≤ 6) (nz : f ≠ 0) : kappa K ρ μ ≤ density (support f) := by
  exact (Lax641446.LineSupport.gap f D.weight H 6 ρ μ D.nonnegative D.total geo.scalar geo.outside
    (fun x h hh => by obtain ⟨p,dp,vals⟩ := lines x h hh; exact ⟨p,dp.trans deg,vals⟩) geo.internal).resolve_left nz

theorem half_outside {A : Type} [AddCommGroup A] [Fintype A] (S : AddSubgroup A) (proper : S≠⊤) :
    (1/2:ℝ) ≤ 𝔼 a : A, if a∉S then 1 else 0 := by
  have card : 2*Fintype.card S ≤ Fintype.card A := by
    have h := Nat.mul_le_mul_right (Nat.card S) (S.one_lt_index_of_ne_top proper)
    rw [S.index_mul_card] at h
    simpa only [Nat.card_eq_fintype_card] using h
  have eq : (Finset.univ.filter (fun a : A => a∈S)).card = Fintype.card S := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by simp))
  have split := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun a : A => a∈S)
  rw [eq,Finset.card_univ] at split
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
  apply (le_div_iff₀ (by positivity)).mpr
  have le : Fintype.card A ≤ 2*(Finset.univ.filter (fun a : A => a∉S)).card := by omega
  have hr : (Fintype.card A:ℝ) ≤ 2*(Finset.univ.filter (fun a : A => a∉S)).card := by exact_mod_cast le
  linarith only [hr]

theorem subgroup_cost {A : Type} [AddCommGroup A] [Fintype A] (S : AddSubgroup A) (cost : A → ℝ)
    (nn : ∀ v, 0 ≤ cost v) {κ : ℝ} (pos : 0 ≤ κ) (outside : ∀ v ∉ S, κ ≤ cost v) (proper : S≠⊤) :
    κ/2 ≤ 𝔼 v, cost v := by
  let D := uniform A inferInstance
  have lower : κ*(𝔼 v : A, if v∉S then (1:ℝ) else 0) ≤ 𝔼 v, cost v := by
    rw [← mean_uniform (ne:=inferInstance) (f:=cost),← mean_uniform (ne:=inferInstance) (f:=fun v : A => if v∉S then (1:ℝ) else 0),← mean_scale]
    apply mean_mono; intro v; by_cases h : v∈S
    · simpa [h] using nn v
    · simpa [h] using outside v h
  have bound := mul_le_mul_of_nonneg_left (half_outside S proper) pos
  linarith only [lower,bound]

def stable (B : Submodule K V) (f : V → K) : AddSubgroup B where
  carrier := {v | ∀ x, f (x+(v:V))=f x}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw x; change f (x+((v:V)+(w:V)))=f x
    rw [← add_assoc,hw (x+(v:V)),hv x]
  neg_mem' := by intro v hv x; simpa [sub_eq_add_neg] using (hv (x-(v:V))).symm

omit [Fintype K] [Fintype V] [Module K V] in
theorem diff_cocycle (f : V → K) (u v x : V) : diff f (u+v) x = diff f u (x+v)+diff f v x := by
  simp only [diff,add_right_comm x v]; abel_nf

omit [Fintype K] [Fintype V] in
theorem mem_stable {B : Submodule K V} {f : V → K} {v : B} : v ∈ stable B f ↔ diff f (v:V) = 0 := by
  constructor
  · intro h; funext x; exact sub_eq_zero.mpr (h x)
  · intro eq x; exact sub_eq_zero.mp (congrFun eq x)

def additiveDirections (B : Submodule K V) (f : V → K) : AddSubgroup B where
  carrier := {v | ∀ w : B, w∈stable B (diff f (v:V))}
  zero_mem' := by intro w x; simp [diff]
  add_mem' := by
    intro u v hu hv w x
    simp only [Submodule.coe_add,diff_cocycle]
    rw [show x+(w:V)+(v:V) = x+(v:V)+(w:V) from add_right_comm ..,hu w (x+(v:V)),hv w x]
  neg_mem' := by
    intro u hu w x
    have mov := hu w (x-(u:V))
    change diff f (u:V) ((x-(u:V))+(w:V)) = diff f (u:V) (x-(u:V)) at mov
    have eq₂ : x-(u:V)+(w:V)=x+(w:V)-(u:V) := by abel
    simp only [diff,eq₂,sub_add_cancel] at mov
    change f (x+(w:V)+(-(u:V)))-f (x+(w:V))=f (x+(-(u:V)))-f x
    simp only [← sub_eq_add_neg]; linear_combination -mov

/--
---
conclusion: Lax641446.BankAffinity.invariant
---
The stabilizer is an additive subgroup. If proper, its complement contains
at least half of the translations, each with the support-gap cost.
-/
theorem invariant (D : Law V) (H : Finset V) (ρ μ : ℝ) (geo : Geometry (K:=K) D H ρ μ)
    (B : Submodule K V) (f : V → K) (lines : Along H 2 f) (τ : ℝ) (margin : 2*τ < kappa K ρ μ)
    (test : (𝔼 v : B, density (support (diff f (v:V)))) ≤ τ) :
    ∀ v : B, ∀ x, f (x+(v:V)) = f x := by
  have nn (v : B) : 0 ≤ density (support (diff f (v:V))) := by unfold density; positivity
  have pos : 0 ≤ kappa K ρ μ := by
    have av : 0 ≤ (𝔼 v : B, density (support (diff f (v:V)))) := Finset.expect_nonneg (fun v _ => nn v)
    linarith only [av,test,margin]
  have eq : stable B f = ⊤ := by
    by_contra no
    have lower := subgroup_cost (stable B f) _ nn pos (fun v nv =>
      gap geo (along_diff lines (v:V)) (by decide) (fun z => nv (mem_stable.mpr z))) no
    linarith only [lower,test,margin]
  intro v; have mem : v∈stable B f := eq ▸ AddSubgroup.mem_top v
  exact mem

/--
---
conclusion: Lax641446.BankAffinity.affine
---
If a first difference is not invariant, it fails on at least half the
second translations. If the subgroup of invariant first differences is
proper, that occurs for at least half the first translations as well.
The support gap thus forces exact additivity. For each scalar, the kernel
of the scalar discrepancy is a subgroup and the same argument makes it full.
-/
theorem affine (D : Law V) (H : Finset V) (ρ μ : ℝ) (geo : Geometry (K:=K) D H ρ μ)
    (B : Submodule K V) (f : V → K) (lines : Along H 2 f) (τ : ℝ) (margin : 4*τ < kappa K ρ μ)
    (addTest : (𝔼 v : B, 𝔼 w : B, density (support (diff (diff f (v:V)) (w:V)))) ≤ τ)
    (smulTest : ∀ a : K, (𝔼 v : B, density (support (scalarError f a (v:V)))) ≤ τ) :
    ∀ x, ∃ l : B →ₗ[K] K, ∀ v : B, diff f (v:V) x = l v := by
  let κ := kappa K ρ μ
  let cost (v w : B) := density (support (diff (diff f (v:V)) (w:V)))
  have nn (v w : B) : 0 ≤ cost v w := by unfold cost density; positivity
  have avg (v : B) : 0 ≤ (𝔼 w, cost v w) := Finset.expect_nonneg (fun w _ => nn v w)
  have nonneg : 0 ≤ τ := (Finset.expect_nonneg (fun v _ => avg v)).trans addTest
  have pos : 0 ≤ κ := by dsimp [κ]; linarith only [nonneg,margin]
  have inner (v : B) (outside : v∉additiveDirections B f) : κ/2 ≤ 𝔼 w, cost v w := by
    apply subgroup_cost (stable B (diff f (v:V))) _ (nn v) pos
    · intro w miss; exact gap geo (along_diff (along_diff lines (v:V)) (w:V)) (by decide) (fun z => miss (mem_stable.mpr z))
    · intro top; apply outside; intro w; rw [top]; exact AddSubgroup.mem_top _
  have full : additiveDirections B f = ⊤ := by
    by_contra proper
    have outer := subgroup_cost _ _ avg (div_nonneg pos (by norm_num)) inner proper
    change _ ≤ τ at addTest
    change 4*τ < κ at margin
    change κ/2/2 ≤ _ at outer
    linarith only [outer,addTest,margin]
  have invariant (v w : B) : w ∈ stable B (diff f (v:V)) :=
    (show v∈additiveDirections B f from full ▸ AddSubgroup.mem_top v) w
  have add (v w : B) (x : V) : diff f (↑(v+w):V) x = diff f (v:V) x+diff f (w:V) x := by
    rw [Submodule.coe_add,diff_cocycle,invariant v w x]
  let defects (a : K) : B →+ (V → K) := {
    toFun := fun v => scalarError f a (v:V)
    map_zero' := by funext x; simp [scalarError,diff]
    map_add' := by
      intro v w; funext x
      change diff f (↑(a • (v+w)):V) x - a*diff f (↑(v+w):V) x = _
      rw [smul_add,add,add]; change _ = (_-a*_) + (_-a*_)
      simp only [Submodule.coe_smul_of_tower]; ring }
  have homogeneous (a : K) : (defects a).ker = ⊤ := by
    by_contra proper
    have cost_nn (v : B) : 0 ≤ density (support (scalarError f a (v:V))) := by unfold density; positivity
    have lower := subgroup_cost (defects a).ker _ cost_nn pos (fun v miss => gap geo (along_scalar lines a (v:V))
      (by decide) (fun eq => miss ((AddMonoidHom.mem_ker ..).mpr eq))) proper
    have bound := smulTest a; change 4*τ < κ at margin
    linarith only [nonneg,lower,bound,margin]
  intro x
  refine ⟨{ toFun := fun v => diff f (v:V) x
            map_add' := fun v w => add v w x
            map_smul' := fun a v => ?_ },fun _ => rfl⟩
  have mem : v ∈ (defects a).ker := homogeneous a ▸ AddSubgroup.mem_top v
  exact sub_eq_zero.mp (congrFun ((AddMonoidHom.mem_ker ..).mp mem) x)

end
end Lax641446Proofs.BankAffinity
