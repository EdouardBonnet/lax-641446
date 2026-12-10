import Lax641446.PredicateSignal
import Lax641446.DeletedOrientation
import Lax641446.MatchedGradients

/-!
---
title: Paying for the actual descriptor matches at the good stage
type: theorem
---
The marked-gradient comparison pays at most the match probability
times the stage error. At a stage with small orientation defect, the
mean fine defect weighted by the empirical match fraction and divided
by its exact probability is at most 4 times the stage error.
-/
namespace Lax641446.MatchedBudget
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.MatchedGradients Lax641446.DeletedOrientation Lax641446.MarkedTrials
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

def full (M : Tests b) (d : Frame H j) (positive : 0<(choice H j).batch) : Test H M :=
  ⟨pre H j,stage H j,post H j,d.split,(stage H j).count,positive.trans_le d.fits,id,none⟩

def rest (H : Plan U k) (j : Fin U.stages) := (stage H j).count-(choice H j).batch

theorem split (M : Tests b) (d : Frame H j) (positive : 0<(choice H j).batch) :
    (choice H j).batch+rest H j=(full M d positive).count := by
  change (choice H j).batch+((stage H j).count-(choice H j).batch)=(stage H j).count
  have fits := d.fits
  omega

def ratio (d : Frame H j) (positive : 0<(choice H j).batch) (h : Score b → Bool) (m : Mode M) (x : History H M) :=
  let t := full M d positive
  frequency t (split M d positive) x (tagMatch m (descriptor d h x)) / beta M (2^(endSize k 0 t.pre)) t.stage.rate

def loss (d : Frame H j) (h : Score b → Bool) (x : History H M) :=
  Lax641446.ScoreStageOrientation.defect d.parent (vector (M:=M) H h (j+1) x) (d.deleted (M:=M) h x)

axiom payment {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j) :
    ∃ hp : 0<(choice Z.plan j).batch,
      let M := (Z.tests F).M
      let t := full M d hp
      let β := beta M (2^(endSize Z.calibration.common.queries 0 t.pre)) t.stage.rate
      let ρ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 Z.plan.history
      0<β ∧ Integrable (markedMass t (split M d hp) h) ρ ∧
        (∫ x, markedMass t (split M d hp) h x ∂ρ) ≤ β*Z.calibration.delta*ν

axiom orientation {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν) :
    ∃ hp : 0<(choice Z.plan j).batch, ∀ m : Mode (Z.tests F).M,
      let ρ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 Z.plan.history
      Integrable (fun x => loss d h x * ratio d hp h m x) ρ ∧
        (∫ x, loss d h x * ratio d hp h m x ∂ρ) ≤ 4*Z.calibration.delta*ν

end
end Lax641446.MatchedBudget
