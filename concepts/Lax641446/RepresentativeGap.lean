import Lax641446.CompiledInstances

/-!
---
title: The gap on unions of clusters
type: proposition
---
For each positive integer $q$, the polynomial construction has bounded total intercluster capacity. In the positive case a balanced union of clusters cuts capacity at most 22. In the negative case every proper union separating $D$ vertex pairs has capacity greater than $qD/n^2$. The strict bound and the representatives are retained for subsequent reductions.
-/

namespace Lax641446.RepresentativeGap
open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters Lax641446.CompiledInstances

axiom reduction (q : ℕ) (hq : 0 < q) :
  ∃ (W : ℚ) (K : Formula → Core), Writers K ∧
    (∀ F, totalWeight (K F).graph ≤ W) ∧
    (∀ F, Satisfiable F → ∃ S, rounded (K F) S = S ∧ Balanced S ∧ (K F).graph.cutCapacity S ≤ 22) ∧
    (∀ F, ¬ Satisfiable F → ∀ S, rounded (K F) S = S → IsCut S →
      (q : ℚ) * demand S / ((K F).graph.n : ℚ)^2 < (K F).graph.cutCapacity S)

end Lax641446.RepresentativeGap
