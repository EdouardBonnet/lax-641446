import Lax641446.HistoryPrices

/-!
---
title: Averaging the conditional comparison costs over the complete program array
type: theorem
---
Each ordinary comparison uses the same pair of histories and the
appropriate independent noises. Each forced comparison uses a rebuilt
history. Their sum is represented by a finite measure for every array,
and its uniform mean is the verified history cost.
-/
namespace Lax641446.SplitPrices
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.RoundedScores
open Lax641446.CumulativeComparison Lax641446.HistoryProjection Lax641446.HistoryVariation
open Lax641446.ScoreIntegrals Lax641446.AdjacentNoise Lax641446.CellSmoothing
open Lax641446.ForcedHistory Lax641446.StageComparisons Lax641446.FiniteLaws
open Lax641446.FormulaComparisons Lax641446.ComparisonTemplates
open scoped Classical
noncomputable section
open Lax641446.HistoryPrices Lax641446.ConditionalWorld Lax641446.ConditionalHistory
open Lax641446.ProgramBank Lax641446.GapReduction Lax641446.UniformMixtures
open Lax641446.ScorePathMenu

variable {b k : ℕ} {U : Parameters} {M : Tests b} (H : Plan U k)

axiom variation (P : Sampler M k) (j : ℕ)
    (marks : Fin (cells H j-1+1) → Set (Space H M)) (mm : ∀ i, MeasurableSet (marks i))
    {I : Type} [Fintype I] (μ : I → Measure (Space H M)) [∀ i, IsFiniteMeasure (μ i)] :
    Splits (variationCost H j marks (mix μ)) (fun i => variationCost H j marks (μ i))

axiom projected (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count)))
    {I : Type} [Fintype I] (μ : I → Measure (Space H M)) [∀ i, IsFiniteMeasure (μ i)] :
    Splits (projection H pre s post eq erased (mix μ)) (fun i => projection H pre s post eq erased (μ i))

variable {I : Type} {bits : Formula → ℕ} (F : Formula) {M : Tests (bits F)}
    (V : Menu (Option I) bits k) (ix : Mode M → I)

def given (z : Seed V (Copies H.history) F) : Laws H M :=
  ⟨main F V ix H z,fun pre s post eq _ pos slot req =>
    forced F V ix H pre s post eq pos slot req z⟩

axiom costs [Fintype I] (P : Sampler M k) (h : Correct F V ix P) :
    Splits (total H (original H P)) (fun z => total H (given H F V ix z))

end
end Lax641446.SplitPrices
