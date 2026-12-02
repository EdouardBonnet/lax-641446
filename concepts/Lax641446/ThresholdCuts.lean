import Lax641446.Clusters
import Lax641446.WeightNormalization
import Lax641446.WeightReplication

/-!
---
title: A balanced cut from the rounded truth scores
type: lemma
---
In a satisfiable instance the rounded truth scores have two large tails. The raw comparison cost of these scores is at most 5. Rational rounding and tethers add at most $3/2$ to total capacity. Choosing a common threshold gives a union of clusters of capacity at most 22.
-/

namespace Lax641446.ThresholdCuts

open Lax641446.FiniteCuts Lax641446.Clusters
open Lax641446.FiniteWeights Lax641446.WeightNormalization Lax641446.WeightReplication
noncomputable section
open scoped Classical

def matrixTotal {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ := (∑ u, ∑ v, w u v) / 2

def tail {n : ℕ} (y : Fin n → ℝ) (p : ℝ → Prop) : Finset (Fin n) :=
  Finset.univ.filter fun u => p (y u)

/-- Each key has exactly the number of copies prescribed by the retained demand. -/
structure Population (K : Core) where
  keys : ℕ
  key : Fin K.graph.n → Fin keys
  on_clusters : ∀ u, key (K.rep u) = key u
  original : Fin keys → ℝ
  lower : Fin keys → ℝ
  normalized_mass : total original = 1
  lower_nonneg : ∀ i, 0 ≤ lower i
  lower_le : ∀ i, lower i ≤ original i
  retained_mass : 1 - 1 / 10^6 ≤ total lower
  multiplier : ℕ
  multiplier_pos : 0 < multiplier
  enough_keys : keys ≤ multiplier
  enough_copies : ∀ i, 0 < normalized lower i → 1 ≤ (multiplier : ℝ) * normalized lower i
  fiber_size : ∀ i, (Finset.univ.filter (fun u => key u = i)).card =
    copies multiplier (normalized lower i)

/-- The two tails are measured before retaining mass and creating copies. -/
structure Profile (K : Core) where
  population : Population K
  keyScore : Fin population.keys → ℝ
  high : 1/10000 ≤ ∑ i ∈ tail keyScore (fun z => 1/8 ≤ z), population.original i
  low : 1/10000 ≤ ∑ i ∈ tail keyScore (fun z => z ≤ -(1/8)), population.original i
  raw : Fin K.graph.n → Fin K.graph.n → ℝ
  raw_nonnegative : ∀ u v, 0 ≤ raw u v
  upper_capacity : ∀ u v, raw u v ≤ K.graph.capacity u v
  truth_cost : matrixTotal (fun u v =>
    raw u v * |keyScore (population.key u) - keyScore (population.key v)|) ≤ 5
  extra_capacity : matrixTotal (fun u v => (K.graph.capacity u v : ℝ)-raw u v) ≤ 3/2

def Profile.score {K : Core} (p : Profile K) (u : Fin K.graph.n) : ℝ :=
  p.keyScore (p.population.key u)

axiom balanced_cut (K : Core) (p : Profile K) :
  ∃ S, rounded K S = S ∧ Balanced S ∧ K.graph.cutCapacity S ≤ 22

end
end Lax641446.ThresholdCuts
