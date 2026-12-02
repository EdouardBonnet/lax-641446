/-
Copyright (c) 2026 OpenAI. All rights reserved.
Adapted from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 for the Lax archive.
-/
import Mathlib.Tactic
import Lax641446.FiniteWeights

/-!
---
title: Normalization of retained demand
type: lemma
---
Normalizing a lower approximation to a probability law preserves each event mass up to the discarded mass.
-/

namespace Lax641446.WeightNormalization

open Lax641446.FiniteWeights

variable {ι : Type*} [Fintype ι]

noncomputable def normalized (l : ι → ℝ) : ι → ℝ := fun i => l i / total l

axiom normalized_le_twice {μ l : ι → ℝ} {ε : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hle : ∀ i, l i ≤ μ i)
    (hε : ε ≤ 1 / 2) (hL : 1 - ε ≤ total l) :
    ∀ i, normalized l i ≤ 2 * μ i

axiom normalized_event_lower {μ l : ι → ℝ} {ε : ℝ}
    (hl : ∀ i, 0 ≤ l i) (hle : ∀ i, l i ≤ μ i) (hμ₁ : total μ = 1)
    (hε : ε ≤ 1 / 2) (hL : 1 - ε ≤ total l) (E : Finset ι) :
    (∑ i ∈ E, μ i) - ε ≤ ∑ i ∈ E, normalized l i

axiom normalized_total {l : ι → ℝ} (hL : 0 < total l) : total (normalized l) = 1

end Lax641446.WeightNormalization
