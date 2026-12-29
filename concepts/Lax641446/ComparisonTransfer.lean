import Lax641446.ScoreWriters

/-!
---
title: Transferring verification to a different comparison sampler
type: theorem
---
It suffices that the new sampler have positive seed weights and
give the same integral for every bounded measurable function of
the two scores. In particular the two samplers can have different
numbers of query slots. Only the new one has to fit the output grid.
-/
namespace Lax641446.ComparisonTransfer
open MeasureTheory Lax641446.RoundedScores Lax641446.ComparisonTemplates
open Lax641446.ScoreWriters Lax641446.FundedHistory Lax641446.FormulaSchedule
noncomputable section

def Same {b a d : ℕ} (U : Scheme b a) (V : Scheme b d) :=
  ∀ g : Score b → Score b → ℝ, Measurable (Function.uncurry g) →
    (∃ B : ℝ, ∀ x y, |g x y|≤B) → U.raw g=V.raw g

axiom bounded {b a d R : ℕ} (U : Scheme b a) (V : Scheme b d) (h : Same U V)
    (pos : ∀ s, 0<V.weight s) (old : U.bounded R) : V.bounded R

variable {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}

open Lax641446.CompiledInstances Lax641446.GapReduction

axiom assemble (V : Verified H E) (a : ℕ) (large : V.a≤a) (U : ∀ F, Scheme (E F).bits a)
    (same : ∀ F, Same (V.scheme F) (U F)) (pos : ∀ F s, 0<(U F).weight s)
    (D : Lax641446.DemandWriters.Draws A.common.queries)
    (S : Lax641446.ComparisonWriters.Samples a V.R V.m)
    (primary : ∀ F, Lax641446.DemandWriters.Reads D (encodeFormula F) (E F).publicSeeds.primary)
    (pairs : ∀ F, Lax641446.ComparisonWriters.Reads S (encodeFormula F) (U F)) :
    ∃ X : Formula → Source, Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (V.W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q)

end
end Lax641446.ComparisonTransfer
