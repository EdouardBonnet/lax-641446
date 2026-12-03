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
  obtain ⟨B,η,M,system,hζ,slack,gap,⟨parameters⟩,estimates⟩ := no
  obtain ⟨family⟩ := Lax641446.PrimitiveFamily.build B
  obtain ⟨checks⟩ := family.negative M.tolerance η hζ.1 hζ.2 slack (Lax641446.PrimitiveFamily.bit_gap B η gap)
  intro h measurable m positive
  by_contra! small
  obtain ⟨Ω,m,⟨widths⟩⟩ := estimates h measurable positive small
  obtain ⟨D⟩ := Lax641446.WidthThreshold.threshold M (100*κ) _ positive widths
  obtain ⟨x,ok⟩ := Lax641446.ExteriorSelection.select M (100*κ) _ (by positivity) positive D
  have valuation := Lax641446.RareConjunction.calibrated M parameters _ _ ok
  rw [system] at valuation
  exact Lax641446.OrdinaryDecoding.obstruction _ M.tolerance checks valuation


end Lax641446Proofs.AnalyticSoundness
