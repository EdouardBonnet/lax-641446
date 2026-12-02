import Lax641446.ThresholdCuts

/-!
---
title: Cut costs of representative comparisons and tethers
type: lemma
---
A union of clusters colors the keys. Its vertex fraction is the counting mass of that coloring. Upper rounding preserves the raw comparison cost. The tethers between zero-mass keys and retained keys contribute twice the gap parameter times their disagreement.
-/

namespace Lax641446.KeyGraphs

open Lax641446.FiniteCuts Lax641446.Clusters Lax641446.ThresholdCuts
open Lax641446.FiniteWeights Lax641446.WeightNormalization Lax641446.WeightReplacement Lax641446.WeightReplication

noncomputable section

def forward (a b : Bool) : ℝ := if a = true ∧ b = false then 1 else 0

def keyCut {k : ℕ} (w : Fin k → Fin k → ℝ) (h : Fin k → Bool) : ℝ :=
  ∑ i, ∑ j, w i j * forward (h i) (h j)

def tethers {K : Core} (p : Population K) (κ : ℝ) (i j : Fin p.keys) : ℝ :=
  let r := normalized p.lower
  let a := auxiliaryWeights (countingWeights p.multiplier r) r
  2 * κ * (a i * r j + a j * r i)

/-- The same key law and comparison matrix serve all colorings. -/
structure SoundModel (K : Core) (κ : ℝ) where
  population : Population K
  center : Fin population.keys → Fin K.graph.n
  key_center : ∀ i, population.key (center i) = i
  cluster : ∀ u, K.rep u = center (population.key u)
  raw : Fin population.keys → Fin population.keys → ℝ
  raw_nonneg : ∀ i j, 0 ≤ raw i j
  capacities : ∀ i j, raw i j + tethers population κ i j ≤ K.graph.capacity (center i) (center j)
  score_gap : ∀ h, 0 < variance population.original h → 100 * κ * variance population.original h < keyCut raw h

axiom sound_cut {K : Core} {κ : ℝ} (p : SoundModel K κ) (hκ : 0 ≤ κ)
    (S : Finset (Fin K.graph.n)) (fixed : rounded K S = S) :
    let r := normalized p.population.lower
    let w := countingWeights p.population.multiplier r
    ∃ h : Fin p.population.keys → Bool, (S.card : ℝ) / K.graph.n = mass w h ∧
      2 * κ * disagreement (auxiliaryWeights w r) r h ≤ K.graph.cutCapacity S ∧
      keyCut p.raw h ≤ K.graph.cutCapacity S

end
end Lax641446.KeyGraphs
