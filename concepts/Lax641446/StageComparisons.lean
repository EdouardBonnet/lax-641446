import Lax641446.ProjectionBudget
import Lax641446.ForcedBudget
import Lax641446.FormulaHistory

/-!
---
title: All funded comparison forms at one stage of the formula reduction
type: construction
---
The marked, projected and forced comparisons have a common numerical
radius and mass bound fixed by the schedule. On every formula they can
therefore use one grid. A low cost for any individual form controls
its designated gradient or smoothing error on the sampled history.
-/
namespace Lax641446.StageComparisons
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreHistory Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.GapReduction Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.ExteriorSelection Lax641446.ComparisonTemplates
noncomputable section
variable {q b k : ℕ} {U : Parameters} {M : Tests b}

abbrev Form (M : Tests b) := Option (Bool ⊕ Lax641446.ForcedHistory.Request M)

def capacity (H : Plan U k) (before : List StageChoice) (S : StageChoice) :=
  let j := before.length
  let J := 2^(endSize k 0 (before.map live))
  |U.T/U.marked J S*Lax641446.HistoryVariation.cells H j*(15/(8*H.radius (j+1)))|+
    |U.T*U.stages*((J:ℝ)*(15/(8*H.radius j)))|+|U.T/(U.e*U.p*(S.scale:ℝ)^2)|+|U.T/((S.scale:ℝ)*U.Δ/(2:ℝ)^J)|

def radius (H : Plan U k) (before : List StageChoice) (S : StageChoice) :=
  let j := before.length
  let force := Lax641446.ForcedHistory.bound H.history (live S)
  ⌈(⌈Lax641446.CumulativeComparison.radius H j⌉₊:ℝ)+H.radius (j+1)⌉₊ + ⌈Lax641446.HistoryProjection.limit H j (live S)⌉₊ +
    ⌈force+Lax641446.HistoryNoise.budget H.history H.radius j⌉₊ + ⌈force+Lax641446.HistoryNoise.budget H.history H.radius (j+1)⌉₊

def controls (H : Plan U k) (P : Lax641446.PresentedTrials.Sampler M k) (before : List StageChoice) (S : StageChoice) (later : List StageChoice)
    (form : Form M) (h : Score b → Bool) (ν : ℝ) : Prop :=
  let pre := before.map live
  let post := later.map live
  let s := live S
  let j := before.length
  let J := 2^(endSize k 0 pre)
  match form with
  | none => ∃ (eq : H.history=pre++s::post) (cnt : S.batch+(S.slots/2-S.batch)=s.count),
    U.T/U.marked J S*Lax641446.HistoryVariation.variation H P pre.length (Lax641446.HistoryMarks.active H pre s post eq _ _ cnt) h ≤U.T*ν
  | some (.inl dropBatch) => ∃ (eq : H.history=pre++s::post) (small : S.batch≤s.count),
    let erased := if dropBatch then some (Lax641446.ProjectionBudget.subbatch S small) else none
    (∫ z, Lax641446.HistoryProjection.defect H.history pre s post eq erased (H.radius j) (H.radius (j+1)) h z ∂Lax641446.CumulativeComparison.law H P)≤ν/U.stages
  | some (.inr req) => ∃ (eq : H.history=pre++s::post) (pos : 0<Lax641446.ForcedBudget.count S req) (size : Lax641446.ForcedBudget.count S req≤s.count),
    let Q := Lax641446.ForcedHistory.law H P pre s post eq pos (fun i => i.castLE size) req
    (∫ x, |Lax641446.AdjacentNoise.average H j j h x-Lax641446.AdjacentNoise.average H j (j+1) h x| ∂Q)≤Lax641446.ForcedBudget.allowance U J S req*ν

axiom realized (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice) (split : H.choices.reverse=before++S::later)
    (form : Form E.M) (a R : ℕ) (fit : endSize A.common.queries 0 H.history+endSize A.common.queries 0 H.history≤a)
    (room : radius H before S≤R) : ∃ V : Scheme E.bits a, V.bounded R ∧ V.raw (fun _ _ => 1)≤capacity H before S ∧
    (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → V.raw (fun X Y => |X w-Y w|)≤(A.funding hq).budget) ∧
    ∀ h : Score E.bits → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤T q*ν → controls H E.sampler before S later form h ν

end
end Lax641446.StageComparisons
