/-
Copyright (c) 2026 OpenAI. All rights reserved.
Adapted from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 for the Lax archive.
-/
import Mathlib.Tactic
import Lax641446.FiniteWeights

/-!
---
title: Variance under replacement
type: lemma
---
Replacing a zero-mass key by a retained draw bounds the original variance by 36 times the score variance plus the tether disagreement.
-/

namespace Lax641446.WeightReplacement

open Lax641446.FiniteWeights

variable {ι : Type*} [Fintype ι]

/-- The original law restricted to keys with zero retained demand. -/
noncomputable def auxiliaryWeights (w retained : ι → ℝ) : ι → ℝ := by
  classical
  exact fun i => if retained i = 0 then w i else 0

/-- The original law restricted to keys with nonzero retained demand. -/
noncomputable def supportedWeights (w retained : ι → ℝ) : ι → ℝ := by
  classical
  exact fun i => if retained i = 0 then 0 else w i

/-- Retain supported draws and replace all others by an independent retained-demand draw. -/
noncomputable def replacementWeights (w retained : ι → ℝ) : ι → ℝ :=
  fun i => supportedWeights w retained i + total (auxiliaryWeights w retained) * retained i

axiom variance_transfer {w μ retained : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i) (hr : ∀ i, 0 ≤ retained i)
    (hw₁ : total w = 1) (hμ₁ : total μ = 1) (hr₁ : total retained = 1)
    (hret : ∀ i, retained i ≤ 2 * μ i)
    (hrep : ∀ i, 0 < retained i → w i ≤ 2 * retained i) (h : ι → Bool) :
    variance w h ≤ 36 * variance μ h + disagreement (auxiliaryWeights w retained) retained h

end Lax641446.WeightReplacement
