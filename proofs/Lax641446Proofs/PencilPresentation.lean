import Lax641446.PencilPresentation
import Lax641446Proofs.CleanRelations
import Mathlib.Tactic

namespace Lax641446Proofs.PencilPresentation
open Lax641446.PencilPresentation Lax641446.MatrixQuestions Lax641446.MatrixVerifier Lax641446.BlockLayout
open Lax641446.RankWalk Lax641446.MaskedParity Lax641446.BlockDirections Lax641446.BankAffinity
open Lax641446.CleanRelations Lax641446.QuadraticLines Lax641446.PrefixLaws
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [CharP K 2] {d : ℕ} {μ : ℝ}
variable (C : Pencil K d μ)

/--
---
conclusion: Lax641446.PencilPresentation.support
---
Positive weight in the pushforward requires a preimage in the finite
sampler. Reindex its two block vectors by the named block groups.
-/
theorem support (times : Nonempty (Times K)) (h : G C.u) (pos : 0 < (position C times).directions.weight h) :
    ∃ j c e, h=direction C.u j c e := by
  have source : ∃ (j : Fin C.m) (c e : Vec K (Fintype.card Groups)), layout C (rankOne C.u j c e)=h := by
    by_contra! no
    simp [position,sampledLaw,mapLaw,no] at pos
  obtain ⟨j,c,e,rfl⟩ := source
  exact ⟨j,c ∘ number,e ∘ number,rfl⟩

/--
---
conclusion: Lax641446.PencilPresentation.commonDirections
---
Intersect the three block-permutation pullbacks, then keep the
positive-weight directions. Removing the zero-weight directions adds
no missing mass. The identity permutation gives the unpermuted lines.
-/
theorem commonDirections (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (H : Finset (G C.u)) (δ : ℝ) (f : G C.u → K)
    (loss : eventProb (position C times).directions (fun h => h∉H)≤δ)
    (lines : ∀ x, ∀ h∈H, Line f x h) :
    ∃ J : Finset (G C.u), Geometry (K:=K) (position C times).directions J (3*δ) μ ∧
      Along J 2 f ∧ (∀ i V, Along J 2 (fun A => f (permute C.u i A+V))) ∧
      ∀ h∈J, ∃ j c e, h=direction C.u j c e := by
  let R := walk C times bit nb
  let D : Lax641446.ExteriorSelection.Law (G C.u) := (position C times).directions
  let π (i : Fin 3) : Equiv.Perm (Fin (Fintype.card Groups)) := (number.symm.trans (swapLabel i)).trans number
  let H0 : Finset (G C.u) := common R π H
  let J : Finset (G C.u) := H0.filter (fun h => 0<D.weight h)
  have geo := Lax641446.BlockDirections.geometry R π H δ loss
  have eq (i : Fin 3) (A : G C.u) : swap R (π i) A=permute C.u i A := by
    funext a b
    change A (number.symm (π i (number a))) (number.symm (π i (number b))) = A ((swapLabel i) a) ((swapLabel i) b)
    simp [π]
  have sub {h : G C.u} (hh : h∈J) : h∈H0 := (Finset.mem_filter.mp hh).1
  have perm (i : Fin 3) (V : G C.u) : Along J 2 (fun A => f (permute C.u i A+V)) := by
    intro A h hh
    have p := Lax641446.BlockDirections.permuted R π H f lines i V A h (sub hh)
    simpa only [eq] using p
  refine ⟨J,⟨geo.scalar,?_,geo.internal⟩,?_,perm,fun h hh =>
    Lax641446.PencilPresentation.support C times h (Finset.mem_filter.mp hh).2⟩
  · refine Eq.trans_le ?_ geo.outside
    rw [←Lax641446Proofs.CleanRelations.prob_out,←Lax641446Proofs.CleanRelations.prob_out]
    unfold eventProb
    apply Lax641446Proofs.PrefixLaws.mean_congr
    intro h pos
    have eq : h∈J ↔ h∈H0 := by simp [J,show 0<D.weight h from pos]
    by_cases hx : h∈common R π H <;> simp [eq,H0,hx]
  · have id (A : G C.u) : permute C.u 0 A=A := by
      funext i j; change A (swapLabel 0 i) (swapLabel 0 j)=A i j
      simp [swapLabel]
    simpa only [id,add_zero] using perm 0 0

end
end Lax641446Proofs.PencilPresentation
