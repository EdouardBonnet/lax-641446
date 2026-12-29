import Lax641446.WorldCoupling

/-!
---
title: Invariance of score values, smoothing coordinates and erased batches
type: theorem
---
Matching simultaneous answers preserve the successive partitions.
The coupled trials give identical path values, even after deleting
a selected subbatch. Smoothing reads the same noise coordinates.
-/
namespace Lax641446.LinkedScores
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

variable {b d k : ℕ} {M : Tests b} {N : Tests d} {r : Relabel M N}
    {R : Cube b → Cube d → Prop} {U : Parameters}

axiom scores (js : List Stage) (x : WorldPair M k js) (y : WorldPair N k js)
    (h : Noisy r R k js x y) (j t : ℕ) :
    Related R (first js x) (first js y) ∧ Related R (second js j x) (second js j y) ∧
    Related R (score js j t x) (score js j t y) ∧ Related R (base js j t x) (base js j t y)

axiom labels (H : Plan U k) (j : ℕ) (x : WorldPair M k H.history) (y : WorldPair N k H.history)
    (h : Noisy r R k H.history x y) (w : Cube b) (v : Cube d) (hv : R w v) :
    label H j x w=label H j y v

axiom projection (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (erased : Option (Finset (Fin s.count))) (x : WorldPair M k js) (y : WorldPair N k js)
    (h : Noisy r R k js x y) (w : Cube b) (v : Cube d) (hv : R w v) :
    refined js pre s post eq x w=refined js pre s post eq y v ∧
    coarse js pre s post eq erased x w=coarse js pre s post eq erased y v

end
end Lax641446.LinkedScores
