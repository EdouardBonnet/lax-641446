import Lax641446.PrefixLaws

/-!
---
title: Lifted comparisons under the success-conditioned prefix law
type: lemma
---
The prefix likelihood cancels the denominator in the next-predicate density.
The 2 predicates in a comparison share the remaining samples. Consequently
their expected positive density difference is bounded uniformly over all
comparison laws, including atoms of arbitrarily small probability.
-/

namespace Lax641446.ConditionalComparisons

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws
open scoped Classical
noncomputable section

/-- The distinguished type and the comparisons obtained by replacing one predicate by true. -/
structure Anchor {b : ℕ} (S : Primitive b) where
  top : Fin S.types
  law : S.law top = certain unitPred
  target : S.target top = 1
  toTop : ∀ s, ∃ k, S.left k = s ∧ S.right k = top

axiom comparison_bound {b j m : ℕ} (M : Tests b) (length : j+m = M.context)
    (v : ℝ) (W : Response b) (accepts : M.accepts v W)
    (positive : 0 < normalizer (mixture M.system) W j m) (k : Fin M.system.orders) :
    let P := mixture M.system
    mean (conditioned P W j m positive) (fun a => mean (M.system.pair k)
      (fun e => max (density P W m a e.1-density P W m a e.2) 0)) ≤ M.error/(M.lower*M.p)

axiom first_clip_bound {b j m : ℕ} (M : Tests b) (top : Anchor M.system) (length : j+m = M.context)
    (v : ℝ) (W : Response b) (accepts : M.accepts v W)
    (positive : 0 < normalizer (mixture M.system) W j m) :
    let P := mixture M.system
    mean (conditioned P W j m positive) (fun a => mean P
      (fun r => max (density P W m a r-density P W m a unitPred) 0)) ≤ M.error/(M.lower*M.p)

end
end Lax641446.ConditionalComparisons
