/-
Copyright (c) 2026 OpenAI. All rights reserved.
Adapted from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 for the Lax archive.
-/
import Mathlib.Tactic

/-!
---
title: Finite Boolean weights
type: lemma
---
Disagreement of independent draws expresses Boolean variance. Domination of both draws compares the variances of 2 laws.
-/

namespace Lax641446.FiniteWeights

variable {ι : Type*} [Fintype ι]

def indicator (b : Bool) : ℝ := if b then 1 else 0

def disagree (b c : Bool) : ℝ := if b = c then 0 else 1

def total (w : ι → ℝ) : ℝ := ∑ i, w i

def mass (w : ι → ℝ) (h : ι → Bool) : ℝ := ∑ i, w i * indicator (h i)

def variance (w : ι → ℝ) (h : ι → Bool) : ℝ := mass w h * (1 - mass w h)

/-- The weight of a disagreement for two independent draws (not necessarily normalized). -/
def disagreement (w u : ι → ℝ) (h : ι → Bool) : ℝ :=
  ∑ i, w i * ∑ j, u j * disagree (h i) (h j)

axiom variance_domination {w u : ι → ℝ} {A : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hw₁ : total w = 1) (hu₁ : total u = 1) (hA : 0 ≤ A)
    (hdom : ∀ i, w i ≤ A * u i) (h : ι → Bool) :
    variance w h ≤ A ^ 2 * variance u h

axiom variance_change {z r L : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (h₁ : z - r ≤ L) (h₂ : r - z ≤ L) :
    z * (1 - z) ≤ r * (1 - r) + L

axiom self_disagreement (w : ι → ℝ) (hw : total w = 1) (h : ι → Bool) :
    disagreement w w h = 2 * variance w h

end Lax641446.FiniteWeights
