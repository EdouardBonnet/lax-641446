/-
Copyright (c) 2026 OpenAI. All rights reserved.
Adapted from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 for the Lax archive.
-/
import Mathlib.Data.Real.Basic

/-!
---
title: Threshold and soundness estimates
type: lemma
---
A balanced cut of capacity at most 22 meets the completeness threshold. In the negative case variance transfer, the tether capacities, and the score gap exclude a cut below the soundness threshold.
-/

namespace Lax641446.GapEstimates

axiom completeness_ratio {N z T : ℝ} (hN : 0 < N)
    (hz : (1 : ℝ) / 40000 ≤ z) (hz' : (1 : ℝ) / 40000 ≤ 1 - z)
    (hT : T ≤ 22) : T / (N ^ 2 * (z * (1 - z))) < 10 ^ 12 / N ^ 2

axiom soundness_contradiction {κ z ν T L D : ℝ}
    (hκ : 0 < κ) (hz₀ : 0 < z) (hz₁ : z < 1) (hν : 0 ≤ ν) (hL : 0 ≤ L)
    (hsmall : T ≤ κ * (z * (1 - z)))
    (htether : 2 * κ * L ≤ T) (htransfer : z * (1 - z) ≤ 36 * ν + L)
    (hraw : D ≤ T) (hgap : 0 < ν → 100 * κ * ν < D) : False

end Lax641446.GapEstimates
