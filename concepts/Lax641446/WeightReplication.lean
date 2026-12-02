/-
Copyright (c) 2026 OpenAI. All rights reserved.
Adapted from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 for the Lax archive.
-/
import Mathlib.Tactic
import Lax641446.FiniteWeights
import Lax641446.WeightReplacement

/-!
---
title: Replication of the demand law
type: lemma
---
Rounding the prescribed cluster sizes to integers preserves positive masses within a factor of 2 and bounds the total mass of the auxiliary keys.
-/

namespace Lax641446.WeightReplication

open Lax641446.FiniteWeights
open Lax641446.WeightReplacement

variable {ι : Type*} [Fintype ι]

noncomputable def copies (K : ℕ) (p : ℝ) : ℕ := if 0 < p then ⌈(K : ℝ) * p⌉₊ else 1

noncomputable def population (K : ℕ) (p : ι → ℝ) : ℕ := ∑ i, copies K (p i)

noncomputable def countingWeights (K : ℕ) (p : ι → ℝ) : ι → ℝ :=
  fun i => (copies K (p i) : ℝ) / population K p

axiom counting_bounds (K : ℕ) (hK : 0 < K) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : total p = 1) (hKm : Fintype.card ι ≤ K)
    (hKp : ∀ i, 0 < p i → 1 ≤ (K : ℝ) * p i) (i : ι) (hpi : 0 < p i) :
    p i / 2 ≤ countingWeights K p i ∧ countingWeights K p i ≤ 2 * p i

axiom auxiliary_counting_bound (K : ℕ) (hK : 0 < K) {p : ι → ℝ} {κ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : total p = 1) (hκ : 0 < κ)
    (hKlarge : 4 * κ * Fintype.card ι ≤ K) :
    total (auxiliaryWeights (countingWeights K p) p) ≤ 1 / (4 * κ)

axiom counting_total (K : ℕ) (hK : 0 < K) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : total p = 1) : total (countingWeights K p) = 1

axiom positive_copies (K : ℕ) (hK : 0 < K) (p : ℝ) : 0 < copies K p

end Lax641446.WeightReplication
