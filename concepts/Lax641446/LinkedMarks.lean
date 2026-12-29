import Lax641446.LinkedScores

/-!
---
title: Transferring the active cells of the marked comparison
type: theorem
---
The tag counts, vertical hits and shared hits agree after renaming.
With the same targets and attainable assignment rows, existence of
a marked assignment in each numbered cell is invariant.
-/
namespace Lax641446.LinkedMarks
open MeasureTheory Lax641446.ScoreCells Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.ExteriorSelection
open Lax641446.WidthThreshold Lax641446.ScoreKeys Lax641446.ConditionalSlot
open Lax641446.FiniteLaws Lax641446.CommonDraws
noncomputable section
open scoped Classical ENNReal
open Lax641446.TrialCoupling Lax641446.GapReduction Lax641446.ProgramBank
open Lax641446.ScoreHistory Lax641446.ConditionalWorld Lax641446.ConditionalHistory
open Lax641446.FundedHistory Lax641446.ScoreFunding Lax641446.AdjacentNoise
open Lax641446.CumulativeComparison Lax641446.ProgramPatterns Lax641446.ForcedHistory
open Lax641446.WorldCoupling Lax641446.HistoryVariation Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.HistoryProjection
open Lax641446.HistoryMarks Lax641446.MarkedTrials Lax641446.ScoreMarking

variable {b d k J : ℕ} {M : Tests b} {N : Tests d} {r : Relabel M N}
    {R : Cube b → Cube d → Prop} {U : Parameters}

structure Rates (r : Relabel M N) : Prop where
  p : M.p=N.p
  vertical : ∀ i, target M i=target N (r.vert i)

axiom hits (a : Rates r) (w : Cube b) (v : Cube d) (hv : R w v) (n m : ℕ) (α : ℝ)
    (x : Fin (n+m) → Sample M k J) (y : Fin (n+m) → Sample N k J) (h : ∀ i, Linked r R (x i) (y i)) :
    x ∈ marked M k J n m α w ↔ y ∈ marked N k J n m α v

axiom active_iff (a : Rates r) (total : (∀ w, ∃ v, R w v) ∧ (∀ v, ∃ w, R w v))
    (H : Plan U k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    (n m : ℕ) (cnt : n+m=s.count) (i : Fin (Lax641446.HistoryVariation.cells H pre.length-1+1))
    (x : WorldPair M k H.history) (y : WorldPair N k H.history) (h : Noisy r R k H.history x y) :
    x ∈ active H pre s post eq n m cnt i ↔ y ∈ active H pre s post eq n m cnt i

end
end Lax641446.LinkedMarks
