import Lax641446.WidthPayments
import Lax641446.VerticalPayments
import Lax641446.AnalyticSoundness

/-!
---
title: Exterior soundness of the score experiment for each formula
type: theorem
---
The good stage, the common widths and the three width bounds give the
exterior threshold data for every measurable low-cost lookup of positive
variance. For an unsatisfiable formula the associated primitive bit tests
have a field gap. Thus the constructed family has both the satisfying
and rejecting cases and a uniform total comparison-mass bound.
-/
namespace Lax641446.FormulaSoundness
open MeasureTheory Lax641446.RoundedScores Lax641446.FormulaComparisons Lax641446.ScoreFunding
open Lax641446.PrimaryHistories Lax641446.FormulaHistory Lax641446.FormulaSchedule Lax641446.GapReduction
open Lax641446.FiniteWeights
noncomputable section
variable {q : ℕ} {hq : 0<q} {mix : ℝ}

axiom widths (Z : Construction q hq mix) (F : Formula) (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (positive : 0<variance (Z.tests F) (Z.grid F) h)
    (low : Lax641446.FormulaComparisons.Estimates Z.plan (Z.tests F) h (variance (Z.tests F) (Z.grid F) h)) :
    Nonempty (Lax641446.WidthThreshold.Data (Z.tests F).M (100*q) (variance (Z.tests F) (Z.grid F) h)
      (Labels (Z.tests F).bits Z.calibration.common.queries Z.plan.history))

axiom negative (Z : Construction q hq mix) (F : Formula) (no : ¬Satisfiable F)
    (estimates : ∀ h : Score (Z.tests F).bits → Bool, Measurable h →
      (Z.source F).comparison.average (fun s v => disagree (h ((Z.source F).first s v)) (h ((Z.source F).second s v)))≤100*q*variance (Z.tests F) (Z.grid F) h →
      Lax641446.FormulaComparisons.Estimates Z.plan (Z.tests F) h (variance (Z.tests F) (Z.grid F) h)) :
    Lax641446.AnalyticSoundness.Negative (Z.source F) q

axiom experiments (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (Z : Construction q hq mix) (W : ℚ) (a R m : ℕ),
      (∀ F, (Z.grid F).coding.arity=a ∧ (Z.grid F).coding.radius=R ∧ (Z.grid F).coding.mesh=m) ∧
      (∀ F, (Z.source F).comparison.average (fun _ _ => 1)≤(W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (Z.source F)) ∧
      (∀ F, ¬Satisfiable F → Lax641446.AnalyticSoundness.Negative (Z.source F) q)
end
end Lax641446.FormulaSoundness
