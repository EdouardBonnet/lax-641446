import Lax641446.AnalyticSoundness
import Mathlib.Tactic

namespace Lax641446Proofs.AnalyticSoundness

open Lax641446.AnalyticSoundness Lax641446.RoundedScores Lax641446.ExteriorSelection MeasureTheory

/--
---
conclusion: Lax641446.AnalyticSoundness.rejects
---
Apply exterior selection to a putative low-cost lookup. The common conjunction
response gives a calibrated primitive valuation, contradicting the primitive obstruction.
-/
theorem rejects (X : Source) (κ : ℕ) (no : Negative X κ) : X.Rejects κ := by
  obtain ⟨M,⟨checks⟩,prefixEstimate,estimates⟩ := no
  intro h measurable m positive
  by_contra! small
  obtain ⟨Ω,m,⟨D⟩⟩ := estimates h measurable positive small
  obtain ⟨x,ok⟩ := Lax641446.ExteriorSelection.select M (100*κ) _ (by positivity) positive D
  obtain ⟨profile⟩ := prefixEstimate _ _ ok
  exact Lax641446.OrdinaryDecoding.obstruction M.system M.tolerance checks
    (Lax641446.EntropyRounding.common M.system M.tolerance profile)


end Lax641446Proofs.AnalyticSoundness
