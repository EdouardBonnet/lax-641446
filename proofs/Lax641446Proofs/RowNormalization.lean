import Lax641446.RowNormalization
import Lax641446Proofs.RowElimination
import Mathlib.Tactic

namespace Lax641446Proofs.RowNormalization
open Lax641446.RowElimination Lax641446.RowNormalization
open Lax641446Proofs.RowElimination
variable {F : Type} [Field F] [DecidableEq F] {m d : ℕ}

theorem available (B : List (Row F m)) (pos : 0 < Module.finrank F (space B)) :
    ∃ j, first B = some j ∧ ∃ v ∈ B, v j ≠ 0 := by
  unfold first
  cases h : (List.finRange m).find? (fun j => B.any (fun x => decide (x j ≠ 0))) with
  | none =>
    have eq : space B = ⊥ := by
      apply le_bot_iff.mp
      apply Submodule.span_le.mpr
      intro v hv
      change v = 0
      funext j
      by_contra hne
      exact List.find?_eq_none.mp h j (List.mem_finRange j)
        (List.any_eq_true.mpr ⟨v,hv,decide_eq_true hne⟩)
    exact (Nat.ne_of_gt pos (Submodule.finrank_eq_zero.mpr eq)).elim
  | some j =>
    have hj := List.find?_some h
    exact ⟨j,rfl,by simpa using hj⟩

theorem enough (B : List (Row F m)) (j : Fin m)
    (large : d+1 ≤ Module.finrank F (space B)) :
    d ≤ Module.finrank F (space (eliminate B (· j))) := by
  let f : Row F m →ₗ[F] F := LinearMap.proj j
  change d ≤ Module.finrank F (space (eliminate B f))
  rw [Lax641446.RowElimination.step]
  have h := (space B).finrank_sup_add_finrank_inf_eq (LinearMap.ker f)
  have k := f.finrank_range_add_finrank_ker
  have u := (space B ⊔ LinearMap.ker f).finrank_le
  have v := f.range.finrank_le
  rw [Module.finrank_self] at v
  omega

/--
---
conclusion: Lax641446.RowNormalization.systematic
---
Each pivot removes at most one dimension. The remaining rows vanish
at that pivot and have an identity submatrix by induction. Subtract
their linear combination from the first row to complete the identity.
-/
theorem systematic (B : List (Row F m)) (d : ℕ) (large : d ≤ Module.finrank F (space B)) :
    ∃ R t, select B d = some (R,t) ∧ (∀ i, R i ∈ space B) ∧
      ∀ i j, R i (t j) = if i=j then 1 else 0 := by
  induction d generalizing B with
  | zero => exact ⟨Fin.elim0, Fin.elim0, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨j,hj,hn⟩ := available B (by omega)
    let f : Row F m →ₗ[F] F := LinearMap.proj j
    let v := pivot B f
    have one : v j = 1 := pivot_one B f hn
    obtain ⟨R,t,hs,mem,ident⟩ := ih _ (enough B j large)
    have prop (i : Fin d) : R i ∈ space B ∧ R i j = 0 := by
      have h : R i ∈ space (eliminate B f) := mem i
      rw [Lax641446.RowElimination.step,Submodule.mem_inf,LinearMap.mem_ker] at h
      exact h
    let u := v - ∑ i, v (t i) • R i
    have head : u ∈ space B := (space B).sub_mem (pivot_mem B _)
      (Submodule.sum_mem _ fun i _ => (space B).smul_mem _ (prop i).1)
    have top : u j = 1 := by
      simp [u,Finset.sum_apply,fun i => (prop i).2,one]
    have rest (k : Fin d) : u (t k) = 0 := by
      simp [u,Finset.sum_apply,ident,mul_ite]
    refine ⟨Fin.cons u R, Fin.cons j t, ?_, ?_, ?_⟩
    · simp [select,hj,hs,extend]
      rfl
    · intro i
      cases i using Fin.cases with
      | zero => exact head
      | succ k => simpa using (prop k).1
    · intro i k
      cases i using Fin.cases <;> cases k using Fin.cases <;>
        simp [top,rest,fun i => (prop i).2,ident,Ne.symm (Fin.succ_ne_zero _)]

end Lax641446Proofs.RowNormalization
