import Lax641446.MatchedBudget

/-!
---
title: The mean orientation defect on the forced replacement paths
type: theorem
---
At the selected stage, redraw a uniformly indexed slot of the tested
subbatch in any prescribed mode, with the deleted-gradient descriptor
and positive orientation. On the rebuilt fine histories the expected
orientation defect is at most 4 times the stage error.
-/
namespace Lax641446.ForcedMatchCost
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.MatchedGradients Lax641446.DeletedOrientation Lax641446.MarkedTrials Lax641446.MatchedBudget
open Lax641446.AdaptiveSlot
noncomputable section
open scoped Classical
variable {b k n r : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def average (D : Test H M) (P : Sampler M k) (cnt : n+r=D.count) (m : Mode M)
    (σ : History H M → Descriptor D) (f : Fin n → History H M → ℝ) :=
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  (∑ i : Fin n, ∫ z, f i (Lax641446.AdaptiveSlot.draw D ((i.castAdd r).cast cnt) m σ z.1 z.2) ∂ρ.prod (freshLaw P m))/n

axiom transfer (D : Test H M) (P : Sampler M k) (cnt : n+r=D.count) (m : Mode M)
    (σ : History H M → Descriptor D) (ms : Measurable σ)
    (stable : ∀ (i : Fin n) y z, σ (Lax641446.RedrawnSlot.redraw D ((i.castAdd r).cast cnt) (y,z))=σ y)
    (f : Fin n → History H M → ℝ) (mf : ∀ i, Measurable (f i)) (C : Fin n → ℝ) (cap : ∀ i y, |f i y|≤C i)
    (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) :
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    average D P cnt m σ f=∫ y, ((∑ i : Fin n, matched D ((i.castAdd r).cast cnt) m σ (f i) y)/n)/β ∂ρ

axiom bound {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν) :
    ∃ hp : 0<(choice Z.plan j).batch, ∀ m : Mode (Z.tests F).M,
      average (full (Z.tests F).M d hp) (Z.tests F).sampler (split (Z.tests F).M d hp) m (descriptor d h) (fun _ => loss d h)
        ≤4*Z.calibration.delta*ν
end
end Lax641446.ForcedMatchCost
