import Lax641446.FormulaSoundness
import Lax641446.ComparisonWriters

/-!
---
title: From query and comparison samplers to the score reduction
type: theorem
---
The numerical estimates concern the underlying scores. They are
independent of the numbering used for rounded keys. Choose a single
polynomial-time numbering for the demand and both comparison endpoints,
then compute the population and all entries of the replicated graph.
-/
namespace Lax641446.ScoreWriters
open MeasureTheory Lax641446.ScoreTestParameters Lax641446.FormulaSchedule Lax641446.FundedHistory
open Lax641446.FormulaDemand Lax641446.GapReduction Lax641446.ComparisonTemplates Lax641446.RoundedScores
open Lax641446.FiniteWeights Lax641446.CompiledInstances
noncomputable section
variable {q : ℕ} {hq : 0 < q} {A : Calibration q} {mix : ℝ}

abbrev Tests (A : Calibration q) (mix : ℝ) :=
  ∀ F, Presentation A.common mix (lower q) (upper q) (clip q) F

structure Verified (H : Plan (A.funding hq) A.common.queries) (E : Tests A mix) where
  a : ℕ
  R : ℕ
  m : ℕ
  W : ℕ
  scheme : ∀ F, Scheme (E F).bits a
  grids : ∀ F, ∃ G : Grid (E F).bits A.common.queries (scales H),
    G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m
  bounded : ∀ F, (scheme F).bounded R
  fine : ∀ F, 2*(1/(2*(m:ℝ)))*(scheme F).raw (fun _ _ => 1)≤1
  mass : ∀ F, (scheme F).raw (fun _ _ => 1)≤W
  truth : ∀ F w, Lax641446.PrimitiveFamily.Perfect (E F).D w →
    (scheme F).raw (fun X Y => |X w-Y w|)<4
  estimates : ∀ F (G : Grid (E F).bits A.common.queries (scales H))
    (h : Score (E F).bits → Bool), Measurable h →
    (scheme F).raw (fun X Y => disagree (h X) (h Y))≤T q*Lax641446.FormulaHistory.variance (E F) G h →
    Lax641446.FormulaComparisons.Estimates H (E F) h (Lax641446.FormulaHistory.variance (E F) G h)

axiom verified (H : Plan (A.funding hq) A.common.queries) (E : Tests A mix) :
    Nonempty (Verified H E)

variable {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}

structure Algorithms (V : Verified H E) where
  demand : Lax641446.DemandWriters.Draws A.common.queries
  comparison : Lax641446.ComparisonWriters.Samples V.a V.R V.m
  primary : ∀ F, Lax641446.DemandWriters.Reads demand (encodeFormula F) (E F).publicSeeds.primary
  pairs : ∀ F, Lax641446.ComparisonWriters.Reads comparison (encodeFormula F) (V.scheme F)

axiom assemble (V : Verified H E) (P : Algorithms V) :
    ∃ X : Formula → Source, Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (V.W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q)

end
end Lax641446.ScoreWriters
