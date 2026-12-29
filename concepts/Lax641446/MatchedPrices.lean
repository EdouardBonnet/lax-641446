import Lax641446.SplitPrices

/-!
---
title: Common numerical measures for the weighted history comparisons
type: theorem
---
Relabel the full list of requests when passing between arrays.
The forced laws, cell restrictions and two gradient projections
then give equal costs for tests agreeing on corresponding scores.
Choose one numerical experiment for each pattern.
-/
namespace Lax641446.MatchedPrices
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
open Lax641446.WorldCoupling Lax641446.LinkedMarks Lax641446.TrialCoupling
open Lax641446.CommonDraws Lax641446.SplitPrices Lax641446.ScoreKeys
open Lax641446.CommonMenu Lax641446.FormulaSchedule Lax641446.ProgramPatterns

variable {b d k : ℕ} {U : Parameters} {M : Tests b} {N : Tests d} (H : Plan U k)
    {r : Relabel M N} {R : Cube b → Cube d → Prop}

structure Paired (r : Relabel M N) (R : Cube b → Cube d → Prop) (L : Laws H M) (K : Laws H N) : Prop where
  common : Coupled L.ordinary K.ordinary (Noisy r R k H.history)
  forced : ∀ (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {n : ℕ} (pos : 0<n) (slot : Fin n → Fin s.count) (req : Request M),
    Coupled (L.changed pre s post eq pos slot req) (K.changed pre s post eq pos slot (request r req))
      (Both r R k H.history)

axiom transfer (P : Sampler M k) (Q : Sampler N k) (a : Rates r)
    (both : (∀ w, ∃ v, R w v) ∧ (∀ v, ∃ w, R w v))
    {L : Laws H M} {K : Laws H N} (h : Paired H r R L K)
    {g : Score b → Score b → ℝ} {g' : Score d → Score d → ℝ}
    (mg : Test g) (mg' : Test g') (eq : Agrees R g g') :
    total H L g=total H K g'

variable {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {E : Lax641446.ScoreWriters.Tests A mix} {I : Type}
    (B : Plan (A.funding hq) A.common.queries)
    {V : Menu (Option I) (fun F => (E F).bits) A.common.queries}

def family (D : Shared I E V) : Family V (Copies B.history) :=
  fun F z => total B (given B F V (D.ix F) z)

axiom invariant (D : Shared I E V) [Fintype I] :
    Invariant V (Copies B.history) (family B D)

axiom numerical (D : Shared I E V) [Fintype I] {a : ℕ}
    (fit : Fintype.card (Slots (Copies B.history) (Option I) × Fin A.common.queries)≤a) :
    ∃ T, ∀ F g, Test g → total B (Lax641446.HistoryPrices.original B (E F).sampler) g =
      Lax641446.HistoryKernel.average V (Copies B.history) fit T F g

end
end Lax641446.MatchedPrices
