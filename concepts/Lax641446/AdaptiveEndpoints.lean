import Lax641446.DeletedOrientation
import Lax641446.AdaptiveSlot

/-!
---
title: Endpoint conversion for the history-dependent parent orientation
type: theorem
---
For either endpoint of each tested path, average the rebuilt
coarse-to-fine smoothing difference over the tested slots. Choosing
the descriptor from the history costs at most the number of possible
descriptors. The funded endpoint comparison absorbs that factor.
-/
namespace Lax641446.AdaptiveEndpoints
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.DeletedOrientation
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

def pinned (side : Bool) (v : Fresh b k) : Fresh b k := (v.1,v.2.1,if side then 1 else 0)

def expectation (D : Test H M) (P : Sampler M k) (m : Mode M) (side : Bool)
    (σ : History H M → Descriptor D) (f : History H M → ℝ) :=
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  ∫ a, ∫ v, f (Lax641446.AdaptiveSlot.draw D a.2 m σ a.1 (pinned side v)) ∂freshLaw P m ∂ρ.prod D.indexLaw

def uniformTest (D : Test H M) (m : Mode M) (side : Bool) : Test H M :=
  { D with req := some (m,side) }

def tested (M : Tests b) (d : Frame H j) (pos : 0<(choice H j).batch) : Test H M :=
  ⟨pre H j,stage H j,post H j,d.split,(choice H j).batch,pos,fun i => i.castLE d.fits,none⟩

def difference (H : Plan U k) (j : ℕ) (h : Score b → Bool) (x : History H M) :=
  |Lax641446.AdjacentNoise.average H j j h x-Lax641446.AdjacentNoise.average H j (j+1) h x|

axiom domination (D : Test H M) (P : Sampler M k) (m : Mode M) (side : Bool)
    (σ : History H M → Descriptor D) (ms : Measurable σ) (f : History H M → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ y, |f y|≤C) (nn : ∀ y, 0≤f y) :
    expectation D P m side σ f ≤ (2:ℝ)^(2^(endSize k 0 D.pre)) * ∫ x, f x ∂(uniformTest D m side).forcedLaw P

axiom funded {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j) (pos : 0<(choice Z.plan j).batch)
    (m : Mode (Z.tests F).M) (side : Bool) :
    expectation (tested (Z.tests F).M d pos) (Z.tests F).sampler m side (descriptor d h) (difference Z.plan j h)
      ≤ (choice Z.plan j).scale * Z.calibration.delta * ν
end
end Lax641446.AdaptiveEndpoints
