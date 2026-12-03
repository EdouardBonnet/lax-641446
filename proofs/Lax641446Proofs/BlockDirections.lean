import Lax641446.BlockDirections
import Lax641446Proofs.RankWalk
import Lax641446Proofs.CleanRelations
import Mathlib.Tactic

namespace Lax641446Proofs.BlockDirections
open Lax641446.BlockDirections Lax641446.MaskedParity Lax641446.RankWalk Lax641446.BankAffinity
open Lax641446.QuadraticLines Lax641446.CleanRelations Lax641446.EntropyRounding
open Lax641446Proofs.CleanRelations
open scoped BigOperators Classical
noncomputable section
variable {b : ℕ} {P : Presentation b} {μ : ℝ} (R : Model P μ)

/--
---
conclusion: Lax641446.BlockDirections.law
---
Apply the same permutation to the coordinates of the two independent
uniform block vectors. Their outer product undergoes exactly the stated
simultaneous block permutation, and the pencil index keeps its original law.
-/
theorem law (π : Equiv.Perm (Fin R.n)) (f : P.space → ℝ) :
    mean P.directions (fun h => f (swap R π h)) = mean P.directions f := by
  rw [RankWalk.law_mean R,RankWalk.law_mean R]
  apply Finset.expect_congr rfl; intro j _
  let perm : Vec P.K R.n ≃ Vec P.K R.n := π.symm.arrowCongr (Equiv.refl P.K)
  have shift (c e : Vec P.K R.n) : swap R π (R.label (rankOne R.u j c e)) =
      R.label (rankOne R.u j (perm c) (perm e)) := by simp [swap,blocks,perm,rankOne]; rfl
  simp only [shift]
  apply Fintype.expect_equiv perm
  intro e; exact Fintype.expect_equiv perm _ _ (fun _ => rfl)

/--
---
conclusion: Lax641446.BlockDirections.geometry
---
Each of the 3 pullbacks has the original missing mass. A union bound
controls their intersection and the original matrix walk supplies its
internal-edge and scalar invariance estimates.
-/
theorem geometry (π : Fin 3 → Equiv.Perm (Fin R.n)) (H : Finset P.space)
    (δ : ℝ) (missing : eventProb P.directions (fun h => h∉H) ≤ δ) :
    Geometry (K:=P.K) P.directions (common R π H) (3*δ) μ := by
  let D := P.directions
  have walk := Lax641446.RankWalk.spatial P μ R
  have scalar := Lax641446Proofs.CleanRelations.scalar_weight D walk.scalar
  refine ⟨scalar,?_,Lax641446.RankWalk.internal P μ R⟩
  rw [← prob_out]
  let miss (i : Fin 3) (h : P.space) := swap R (π i) h∉H
  have loss (i : Fin 3) : eventProb D (miss i) ≤ δ := by
    unfold eventProb miss; refine Eq.trans_le ?_ missing
    exact Lax641446.BlockDirections.law R (π i)
      (fun h => @ite ℝ (h∉H) (Classical.propDecidable _) 1 0)
  refine (prob_mono D (q:=fun h => ∃ i, miss i h) (fun h outside => by simpa [Lax641446.BlockDirections.common,miss] using outside)).trans
    ((prob_any D _).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 3) _ => loss i)

/--
---
conclusion: Lax641446.BlockDirections.permuted
---
A linear block permutation sends a line in a pullback direction to a good
line. Translating its base preserves the same polynomial degree bound.
-/
theorem permuted (π : Fin 3 → Equiv.Perm (Fin R.n)) (H : Finset P.space) (f : P.space → P.K)
    (lines : ∀ x, ∀ h∈H, Line f x h) (i : Fin 3) (v : P.space) :
    Along (common R π H) 2 (fun x => f (swap R (π i) x+v)) := by
  intro x h good
  obtain ⟨p,deg,eval⟩ := lines (swap R (π i) x+v) _ ((Finset.mem_filter.mp good).2 i)
  exact ⟨p,deg,fun t => by simpa only [map_add,map_smul,add_right_comm (swap R (π i) x) v] using eval t⟩

end
end Lax641446Proofs.BlockDirections
