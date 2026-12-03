import Lax641446.QuadraticCorrection
import Lax641446Proofs.CompleteRelations
import Lax641446Proofs.MaskSpectrum
import Mathlib.Tactic

namespace Lax641446Proofs.QuadraticCorrection
open Lax641446.MaskedParity Lax641446.CleanRelations Lax641446.CompleteRelations
open Lax641446.QuadraticLines Lax641446.LineSupport Lax641446.ExteriorSelection Lax641446.EntropyRounding
open scoped Classical BigOperators
noncomputable section

theorem finish {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (D : Law V) (a : Fin 3 ↪ Kˣ) (H : Finset V) (δ γ μ : ℝ) (budget : 27*γ+5*δ < 1)
    (scalar : ∀ (b : Kˣ) (h : V), D.weight ((b:K) • h) = D.weight h)
    (mix : InternalEdgeBound D.weight μ) (dirs : eventProb D (fun h => h∉H) ≤ δ)
    (M : Finset V) (f : V → K) (dense : density M + μ ≤ γ)
    (clean : ∀ y ∉ M, stepMass D.weight M y ≤ γ) (valid : Valid f H M) :
    ∃ f' : V → K, (∀ y ∉ M, f' y=f y) ∧ Valid f' H ∅ := by
  induction M using Finset.strongInduction generalizing f with
  | H M ih =>
    rcases M.eq_empty_or_nonempty with empty | nonempty
    · subst M; exact ⟨f,fun _ _ => rfl,valid⟩
    obtain ⟨x,hx,entry⟩ := Lax641446.CleanSets.peel D μ γ mix M nonempty dense
    obtain ⟨m,consistent⟩ := Lax641446.CompleteRelations.fill D a f H M x δ γ budget scalar dirs clean entry valid
    have inc := Finset.erase_subset x M
    have cap : density (M.erase x)+μ ≤ γ := (add_le_add_left (CleanSets.density_mono inc) μ).trans dense
    have reduced (y : V) (hy : y ∉ M.erase x) : stepMass D.weight (M.erase x) y ≤ γ := by
      refine (CleanSets.step_mono D inc y).trans ?_
      by_cases eq : y=x
      · simpa only [eq] using entry
      · exact clean y (fun mem => hy (Finset.mem_erase.mpr ⟨eq,mem⟩))
    obtain ⟨f',same,allValid⟩ := ih _ (Finset.erase_ssubset hx) (Function.update f x m) cap reduced consistent
    refine ⟨f',fun y outside => (same y (fun hy => outside (inc hy))).trans ?_,allValid⟩
    have ne : y ≠ x := fun eq => outside (eq.symm ▸ hx)
    exact Function.update_of_ne ne m f

/--
---
conclusion: Lax641446.QuadraticCorrection.correct
---
Apply the clean-relation estimate to the matrix walk and fill the marked
points by induction on their number. Every direction in the original common
set now satisfies every four-position identity at every base. Polynomial
interpolation gives degree at most 2 on every such line.
-/
theorem correct {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Lax641446.RankWalk.Model P μ)
    (f : P.space → P.K) (δ : ℝ) (pos : 0 < δ)
    (small : 2*δ+μ < (1/1000)/2)
    (margin : δ+μ < 1-4*(1/1000)-4*δ-2/(Fintype.card P.Kˣ:ℝ))
    (budget : 27*(1/1000)+5*δ < 1) (rare : failure P.directions f ≤ δ^2) :
    ∃ (H : Finset P.space) (f' : P.space → P.K),
      (∀ (a : P.Kˣ) (h : P.space), (a:P.K) • h ∈ H ↔ h∈H) ∧
      eventProb P.directions (fun h => h∉H) ≤ δ ∧
      density (Finset.univ.filter (fun x => f' x ≠ f x)) ≤ 2*δ ∧
      ∀ x, ∀ h∈H, Line f' x h := by
  let D := P.directions
  have mix := Lax641446.RankWalk.internal P μ R
  have walk := Lax641446.RankWalk.spatial P μ R
  have scalar (a : P.Kˣ) (h : P.space) : D.weight ((a:P.K) • h) = D.weight h := by
    have eq := walk.scalar a (fun k => if k=(a:P.K) • h then 1 else 0)
    have inj : Function.Injective (fun k : P.space => (a:P.K) • k) := (MulAction.toPerm a).injective
    simpa [mean,inj.eq_iff,D] using eq.symm
  obtain ⟨stable,dirs,M,dens,entry,valid⟩ := Lax641446.CleanRelations.clean D f δ μ (1/1000) pos
    (by norm_num) small margin scalar mix rare
  have times : Nonempty (Fin 3 ↪ P.Kˣ) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; have size := Lax641446Proofs.MaskSpectrum.large P.fourTimes; omega)
  obtain ⟨f',same,completed⟩ := finish D times.some _ δ (1/1000) μ budget scalar mix dirs M f
    (by linarith only [dens,small]) entry valid
  refine ⟨selected f δ,f',stable,dirs,?_,?_⟩
  · refine (CleanSets.density_mono (t:=M) (fun x hx => ?_)).trans dens
    by_contra absent; exact (Finset.mem_filter.mp hx).2 (same x absent)
  · intro x h hh; apply (Lax641446.QuadraticLines.characterize P.fourTimes f' x h).mpr
    intro t; exact completed h hh x t (fun _ => Finset.notMem_empty _)

end
end Lax641446Proofs.QuadraticCorrection
