import Lax641446.NumericalExperiments
import Lax641446.ScoreKeys
import Lax641446.ScoreTables

/-!
---
title: Transferring an analytic score gap to finite keys
type: proposition
---
A single measurable map rounds scores to keys across both experiments. At a perfect
assignment the rounding error preserves the two tails and increases total comparison
cost by at most 1. Every coloring of keys pulls back to a measurable lookup on scores.
-/

namespace Lax641446.RoundedScores

open MeasureTheory Lax641446.NumericalExperiments Lax641446.FiniteWeights Lax641446.KeyGraphs
open Lax641446.ScoreTables
noncomputable section
open scoped Classical

abbrev Assignment (bits : ℕ) := Fin bits → Bool
abbrev Score (bits : ℕ) := Assignment bits → ℝ

structure Source where
  bits : ℕ
  keys : ℕ
  two : 2 ≤ keys
  demand : Template keys
  comparison : Template (keys*keys)
  norm : demand.average (fun _ _ => 1) = 1
  seedScale : ℕ
  positive : 0 < seedScale
  seeds : ∀ s, 0 < demand.seed s → 1/(seedScale : ℚ) ≤ demand.seed s
  coding : Lax641446.ScoreKeys.Coding bits keys
  demandScore : Fin demand.seeds → (Fin demand.dimension → ℝ) → Score bits
  first : Fin comparison.seeds → (Fin comparison.dimension → ℝ) → Score bits
  second : Fin comparison.seeds → (Fin comparison.dimension → ℝ) → Score bits
  demand_measurable : ∀ s, Measurable (demandScore s)
  first_measurable : ∀ s, Measurable (first s)
  second_measurable : ∀ s, Measurable (second s)
  demand_key : ∀ s, ∀ᵐ x ∂(demand.law (demand.pattern s)), coding.round (demandScore s x) = demand.result s x
  pair_key : ∀ s, ∀ᵐ x ∂(comparison.law (comparison.pattern s)),
    finProdFinEquiv (coding.round (first s x),coding.round (second s x)) = comparison.result s x
  fine : coding.error < 1/16
  budget : 2*coding.error*comparison.average (fun _ _ => 1) ≤ 1
  demand_local : ∀ s, ∀ᵐ x ∂(demand.law (demand.pattern s)), coding.Local (demandScore s x)
  comparison_local : ∀ s, ∀ᵐ x ∂(comparison.law (comparison.pattern s)),
    coding.Local (first s x) ∧ coding.Local (second s x)
  integrable_cost : ∀ w s, Integrable (fun x => |first s x w - second s x w|) (comparison.law (comparison.pattern s))

namespace Source

variable (X : Source)

abbrev round := X.coding.round
abbrev value := X.coding.value
abbrev error := X.coding.error

theorem measurable_round : Measurable X.round := X.coding.measurable_round

theorem demand_error (w : Assignment X.bits) (s : Fin X.demand.seeds) :
    ∀ᵐ x ∂(X.demand.law (X.demand.pattern s)),
      |X.value (X.round (X.demandScore s x)) w - X.demandScore s x w| ≤ X.error :=
  (X.demand_local s).mono (fun _ h => X.coding.accurate _ h w)

theorem comparison_error (w : Assignment X.bits) (s : Fin X.comparison.seeds) :
    ∀ᵐ x ∂(X.comparison.law (X.comparison.pattern s)),
      |X.value (X.round (X.first s x)) w - X.first s x w| ≤ X.error ∧
      |X.value (X.round (X.second s x)) w - X.second s x w| ≤ X.error :=
  (X.comparison_local s).mono (fun _ h => ⟨X.coding.accurate _ h.1 w,X.coding.accurate _ h.2 w⟩)

abbrev tables : Tables where
  keys := X.keys
  two := X.two
  demand := X.demand.experiment
  comparison := X.comparison.experiment
  norm := by simpa only [total,mul_one] using (X.demand.integrate (fun _ => 1)).symm.trans X.norm
  seedScale := X.seedScale
  positive := X.positive
  seeds := X.seeds

def Perfect : Prop := ∃ w : Assignment X.bits,
  1/10000 ≤ X.demand.average (fun s x => if (1:ℝ)/4 ≤ X.demandScore s x w then 1 else 0) ∧
  1/10000 ≤ X.demand.average (fun s x => if X.demandScore s x w ≤ -(1:ℝ)/4 then 1 else 0) ∧
  X.comparison.average (fun s x => |X.first s x w - X.second s x w|) ≤ 4

def Rejects (κ : ℕ) : Prop := ∀ h : Score X.bits → Bool, Measurable h →
  let m := X.demand.average (fun s x => indicator (h (X.demandScore s x)))
  0 < m*(1-m) → 100*κ*(m*(1-m)) < X.comparison.average (fun s x => disagree (h (X.first s x)) (h (X.second s x)))

axiom positive_transfer (yes : X.Perfect) : X.tables.Yes
axiom negative_transfer (κ : ℕ) (no : X.Rejects κ) : X.tables.No κ

end Source
end
end Lax641446.RoundedScores
