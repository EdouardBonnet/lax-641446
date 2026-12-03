import Lax641446.Clusters
import Lax641446.FiniteWeights
import Lax641446.WeightNormalization
import Lax641446.WeightReplication
import Lax641446.ThresholdCuts
import Lax641446.KeyGraphs
import Lax641446.ScoreTables
import Lax641446.DemandSlots
import Lax641446.AnalyticSoundness

/-!
---
title: Rational compilation of the score tests
type: proposition
---
OpenAI's score construction, rational grid integration, and replication of keys produce an intercluster graph of bounded total capacity. A satisfying assignment yields a balanced union of clusters of capacity at most 22. For a negative instance the comparison forms and tethers control each coloring of the keys.

The polynomial-time output includes the designated representatives. Changing the uniform star cost to a fixed rational plus a fixed rational divided by the order uses the same enumeration. This form of the writer also serves the treewidth reduction.
-/

namespace Lax641446.CompiledInstances

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters
open Lax641446.FiniteWeights Lax641446.WeightNormalization
open Lax641446.WeightReplication Lax641446.WeightReplacement

def graphAt (K : Core) (scale base light : ℚ≥0) : Graph :=
  attach K scale (base + (light : ℚ) / K.graph.n) scale.coe_nonneg (by positivity)

def instanceAt (K : Core) (scale base light : ℚ≥0) (t : ℚ) (ht : 0 < t) : Instance where
  graph := graphAt K scale base light
  threshold := t / (K.graph.n : ℚ)^2
  threshold_pos := div_pos ht (sq_pos_of_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) K.graph.two_le))

/-- Polynomial-time writers for the explicit capacity matrix and the optional threshold. -/
structure Writers (K : Formula → Core) : Prop where
  graphs : ∀ a b c : ℚ≥0, Polytime encodeFormula encodeGraph (fun F => graphAt (K F) a b c)
  instances : ∀ (a b c : ℚ≥0) (t : ℚ) (ht : 0 < t),
    let R := fun F => instanceAt (K F) a b c t ht
    Polytime encodeFormula encodeInstance R ∧ ∃ p, OutputBound R p

/-- Finite quantities associated to the binary coloring of a union of clusters. -/
structure ScoreCut (κ z T : ℝ) where
  keys : ℕ
  original : Fin keys → ℝ
  retainedLower : Fin keys → ℝ
  multiplier : ℕ
  color : Fin keys → Bool
  raw : ℝ
  mu_nonneg : ∀ i, 0 ≤ original i
  mu_total : total original = 1
  lower_nonneg : ∀ i, 0 ≤ retainedLower i
  lower_le : ∀ i, retainedLower i ≤ original i
  retained_mass : 1 - 1 / 10^6 ≤ total retainedLower
  multiplier_pos : 0 < multiplier
  enough_keys : keys ≤ multiplier
  enough_copies : ∀ i, 0 < normalized retainedLower i →
    1 ≤ (multiplier : ℝ) * normalized retainedLower i
  counting_mass : z = mass (countingWeights multiplier (normalized retainedLower)) color
  tethers : 2 * κ * disagreement
    (auxiliaryWeights (countingWeights multiplier (normalized retainedLower)) (normalized retainedLower))
    (normalized retainedLower) color ≤ T
  raw_le : raw ≤ T
  score_gap : 0 < variance original color → 100 * κ * variance original color < raw

/-- Build the formula-dependent score tests and their fixed numerical patterns. The comparison
measures must control every measurable Boolean lookup on the actual score functions. -/
axiom analytic_experiments (q : ℕ) (hq : 0 < q) :
  ∃ (κ : ℕ) (W : ℚ) (X : Formula → Lax641446.RoundedScores.Source), q ≤ κ ∧
    Writers (fun F => (X F).tables.core κ) ∧
    (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (W : ℝ)) ∧
    (∀ F, Satisfiable F → Lax641446.DemandSlots.AtWitness (X F)) ∧ (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) κ)

/-- The analytic score tests, the keyed sampling experiments, and polynomial-time output. -/
axiom score_experiments (q : ℕ) (hq : 0 < q) :
  ∃ (κ : ℕ) (W : ℚ) (T : Formula → Lax641446.ScoreTables.Tables), q ≤ κ ∧
    Writers (fun F => (T F).core κ) ∧
    (∀ F, total (T F).comparison.law ≤ (W : ℝ)) ∧
    (∀ F, Satisfiable F → (T F).Yes) ∧ (∀ F, ¬ Satisfiable F → (T F).No κ)

/-- The replicated graph has a common population, the two positive tails, and the negative comparison bound. -/
axiom construct_scores (q : ℕ) (hq : 0 < q) :
  ∃ (κ : ℕ) (W : ℚ) (K : Formula → Core), q ≤ κ ∧ Writers K ∧
    (∀ F, totalWeight (K F).graph ≤ W) ∧
    (∀ F, Satisfiable F → Nonempty (Lax641446.ThresholdCuts.Profile (K F))) ∧
    (∀ F, ¬ Satisfiable F → Nonempty (Lax641446.KeyGraphs.SoundModel (K F) κ))

/-- A satisfying assignment gives an actual balanced cut in the compiled graph. -/
axiom compile (q : ℕ) (hq : 0 < q) :
  ∃ (κ : ℕ) (W : ℚ) (K : Formula → Core), q ≤ κ ∧ Writers K ∧
    (∀ F, totalWeight (K F).graph ≤ W) ∧
    (∀ F, Satisfiable F → ∃ S, rounded (K F) S = S ∧ Balanced S ∧ (K F).graph.cutCapacity S ≤ 22) ∧
    (∀ F, ¬ Satisfiable F → ∀ S, rounded (K F) S = S → IsCut S →
      Nonempty (ScoreCut κ ((S.card : ℝ) / (K F).graph.n) ((K F).graph.cutCapacity S)))

end Lax641446.CompiledInstances
