import Lax641446.StageComparisons

/-!
---
title: The complete family of comparison measures on one formula grid
type: theorem
---
Choose one arity, radius, mesh and mass bound before the formula. The
same finite score source includes the refresh form, the final cell
variation, and every funded comparison at every stage. A satisfying
assignment gives the two demand tails and the witness cost bound. A
low-cost lookup obeys all the individual comparison estimates.
-/
namespace Lax641446.FormulaComparisons
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreHistory Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.GapReduction Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.ExteriorSelection Lax641446.ComparisonTemplates Lax641446.FormulaDemand
noncomputable section
variable {q k : ℕ} {U : Parameters}

def before (H : Plan U k) (j : Fin U.stages) := H.choices.reverse.take j
def afterStage (H : Plan U k) (j : Fin U.stages) := H.choices.reverse.drop (j+1)
def choice (H : Plan U k) (j : Fin U.stages) := H.choices.reverse[j.val]'(by simpa only [List.length_reverse,H.length] using j.isLt)

structure Estimates {hq : 0<q} {A : Calibration q} (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (h : Score E.bits → Bool) (ν : ℝ) : Prop where
  primary : Lax641446.FormulaHistory.Estimates H E h ν
  finalVariation : Lax641446.HistoryVariation.variation H E.sampler (A.stages-1) (fun _ => Set.univ) h≤T q*ν
  stage : ∀ (j : Fin A.stages) (form : Lax641446.StageComparisons.Form E.M),
    Lax641446.StageComparisons.controls H E.sampler (before H j) (choice H j) (afterStage H j) form h ν

axiom family (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) :
    ∃ (a R m W : ℕ), ∀ {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F),
      ∃ (G : Grid E.bits A.common.queries (scales H)) (V : Scheme E.bits G.coding.arity)
        (D : Lax641446.FormulaScores.Certificate E G V) (fine : 2*G.coding.error*V.raw (fun _ _ => 1)≤1),
        G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ V.raw (fun _ _ => 1)≤W ∧
        (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → V.raw (fun X Y => |X w-Y w|)<4) ∧
        (Satisfiable F → Lax641446.TruthSlots.Positive (Lax641446.FormulaScores.source E G V D fine)) ∧
        ∀ h : Score E.bits → Bool, Measurable h →
          V.raw (fun X Y => disagree (h X) (h Y))≤T q*Lax641446.FormulaHistory.variance E G h →
          Estimates H E h (Lax641446.FormulaHistory.variance E G h)

/-- One fixed schedule and its finite score source on every encoded formula. -/
structure Construction (q : ℕ) (hq : 0<q) (mix : ℝ) where
  calibration : Calibration q
  plan : Plan (calibration.funding hq) calibration.common.queries
  tests : ∀ F, Presentation calibration.common mix (lower q) (upper q) (clip q) F
  grid : ∀ F, Grid (tests F).bits calibration.common.queries (scales plan)
  scheme : ∀ F, Scheme (tests F).bits (grid F).coding.arity
  checked : ∀ F, Lax641446.FormulaScores.Certificate (tests F) (grid F) (scheme F)
  fine : ∀ F, 2*(grid F).coding.error*(scheme F).raw (fun _ _ => 1)≤1

def Construction.source {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Formula) :=
  Lax641446.FormulaScores.source (Z.tests F) (Z.grid F) (Z.scheme F) (Z.checked F) (Z.fine F)

axiom instances (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (Z : Construction q hq mix) (W : ℚ) (a R m : ℕ),
      (∀ F, (Z.grid F).coding.arity=a ∧ (Z.grid F).coding.radius=R ∧ (Z.grid F).coding.mesh=m) ∧
      (∀ F, (Z.source F).comparison.average (fun _ _ => 1)≤(W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (Z.source F)) ∧
      ∀ F, ∀ h : Score (Z.tests F).bits → Bool, Measurable h →
        let X := Z.source F
        let m₀ := X.demand.average (fun s v => indicator (h (X.demandScore s v)))
        let ν := m₀*(1-m₀)
        X.comparison.average (fun s v => disagree (h (X.first s v)) (h (X.second s v)))≤100*q*ν →
          Estimates Z.plan (Z.tests F) h ν

end
end Lax641446.FormulaComparisons
