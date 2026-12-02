import Lax641446.CompiledInstances
import Lax641446.ThresholdCuts

namespace Lax641446Proofs.CompiledInstances

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters
open Lax641446.CompiledInstances Lax641446.ThresholdCuts

/--
---
conclusion: Lax641446.CompiledInstances.compile
---
Apply the common-threshold lemma to the rounded truth scores of a satisfying assignment.
-/
theorem compile (q : ℕ) (hq : 0 < q) :
    ∃ (κ : ℕ) (W : ℚ) (K : Formula → Core), q ≤ κ ∧ Writers K ∧
      (∀ F, totalWeight (K F).graph ≤ W) ∧
      (∀ F, Satisfiable F → ∃ S, rounded (K F) S = S ∧ Balanced S ∧ (K F).graph.cutCapacity S ≤ 22) ∧
      (∀ F, ¬ Satisfiable F → ∀ S, rounded (K F) S = S → IsCut S →
        Nonempty (ScoreCut κ ((S.card : ℝ) / (K F).graph.n) ((K F).graph.cutCapacity S))) := by
  obtain ⟨κ,W,K,margin,writers,budget,yes,no⟩ := construct_scores q hq
  refine ⟨κ,W,K,margin,writers,budget,?_,no⟩
  intro F sat
  obtain ⟨profile⟩ := yes F sat
  exact balanced_cut (K F) profile

end Lax641446Proofs.CompiledInstances
