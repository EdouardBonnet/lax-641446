import Lax641446.EvaluationPencil
import Mathlib.Tactic

namespace Lax641446Proofs.EvaluationPencil
open Lax641446.EvaluationPencil Lax641446.FiniteWeights
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] {m : ℕ}

/--
---
conclusion: Lax641446.EvaluationPencil.normalize
---
Restrict evaluation to the previously chosen positions. Rank-nullity
supplies a nonzero function vanishing there. Normalize it at a fresh
position and subtract its multiples from the old functions to keep the
evaluation submatrix equal to the identity.
-/
theorem normalize (L : Submodule K (Fin m → K)) (d : ℕ) (room : d ≤ Module.finrank K L) :
    ∃ (f : Fin d → L) (atPoint : Fin d → Fin m), ∀ i k, (f i:Fin m → K) (atPoint k) = if i=k then 1 else 0 := by
  induction d with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨f,atPoint,identity⟩ := ih (by omega)
    let E : L →ₗ[K] (Fin d → K) := LinearMap.pi (fun i => (LinearMap.proj (R:=K) (atPoint i)).comp L.subtype)
    have rank := E.finrank_range_add_finrank_ker
    have cap : Module.finrank K E.range ≤ d := by simpa using E.range.finrank_le
    have nz : 0 < Module.finrank K E.ker := by omega
    obtain ⟨g,ng⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=K) (M:=E.ker)).mp nz
    have val : ∃ j, (g.1:Fin m → K) j ≠ 0 := by
      by_contra! all; apply ng; apply Subtype.ext; apply Subtype.ext; exact funext all
    obtain ⟨j,hj⟩ := val
    let w : L := ((g.1:Fin m → K) j)⁻¹ • g.1
    have fresh : (w:Fin m → K) j=1 := inv_mul_cancel₀ hj
    have old (i : Fin d) : (w:Fin m → K) (atPoint i)=0 := by
      have z := congrFun (LinearMap.mem_ker.mp g.2) i
      change (g.1:Fin m → K) (atPoint i)=0 at z
      change _*(g.1:Fin m → K) (atPoint i)=0
      rw [z,mul_zero]
    let adjust (i : Fin d) : L := f i - (f i:Fin m → K) j • w
    refine ⟨Fin.cons w adjust,Fin.cons j atPoint,?_⟩
    intro i k; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
    · simpa using fresh
    · simpa [(Fin.succ_ne_zero k).symm] using old k
    · simp [adjust,fresh]
    · simp [adjust,old,identity]

/--
---
conclusion: Lax641446.EvaluationPencil.zero_fraction
---
The multiset of base values of zero branches is contained in the roots
of the norm polynomial with multiplicities. Its cardinality is therefore
bounded by the degree even when several branches vanish at the same base.
-/
theorem zero_fraction (L : Submodule K (Fin m → K)) (rate : ℝ) (norms : NormControl L rate)
    (g : Fin m → K) (belongs : g∈squareSpace L) (nz : g≠0) : (𝔼 j, indicator (decide (g j=0))) ≤ rate := by
  obtain ⟨base,poles⟩ := norms
  obtain ⟨p,_,degree,branch⟩ := poles g belongs nz
  let zeroes := Finset.univ.filter (fun j => g j=0)
  have incl : zeroes.val.map base ≤ p.roots := Multiset.le_iff_count.mpr (fun a => by
    rw [Polynomial.count_roots]; exact branch a)
  have count : zeroes.card ≤ p.natDegree := by
    simpa only [Multiset.card_map,Finset.card_val] using (Multiset.card_le_card incl).trans p.card_roots'
  have nonempty : 0<m := by
    by_contra! no; have eq : m=0 := by omega
    subst m; exact nz (Subsingleton.elim _ _)
  have pos : (0:ℝ)<m := by exact_mod_cast nonempty
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  apply (div_le_iff₀ pos).mpr
  have counted : ∑ j, indicator (decide (g j=0)) = (zeroes.card:ℝ) := by simp [indicator,zeroes]
  rw [counted]; exact (show (zeroes.card:ℝ)≤p.natDegree by exact_mod_cast count).trans degree

end
end Lax641446Proofs.EvaluationPencil
