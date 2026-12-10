import Lax641446.SignedLookups

/-!
---
title: Exterior endpoint losses for the common smoothed lookup
type: theorem
---
Compare the noise-averaged endpoints before taking their positive
difference. Integrate first over the ordinary history and tested slot
at a fixed exterior, and then over the semantic data of the mode.
Averaging the exterior gives precisely the downward change along the
actual rebuilt path.
-/
namespace Lax641446.EndpointCosts
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.ForcedPathLaw
open Lax641446.SignedLookups Lax641446.PrimaryHistories Lax641446.FormulaCapture Lax641446.PrimaryPresentations
open Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

def drop (D : Test H M) (σ : History H M → Descriptor D) (h : Score b → Bool) (e e' : Setting b) (y : History H M × Fin D.count) :=
  max (smoothed D σ h e y-smoothed D σ h e' y) 0

def expense (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (h : Score b → Bool)
    (x : Labels b k H.history) (e e' : Setting b) :=
  ∫ y, drop D σ h e e' y ∂(Lax641446.ExteriorHistories.law H P x).prod D.indexLaw

def cost (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (h : Score b → Bool)
    (m : Mode M) (x : Labels b k H.history) :=
  ∫ v, expense D P σ h x (choose m false v) (choose m true v) ∂dataLaw M m

axiom mean (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (m : Mode M) :
    Measurable (cost D P σ h m) ∧ (∀ x, 0≤cost D P σ h m x ∧ cost D P σ h m x≤1) ∧
    (∫ x, cost D P σ h m x ∂Measure.pi (raw P.primary))=
      ∫ x, max (Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x 0-
        Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x 1) 0 ∂law D P m

axiom paid {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (lowCut : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) (m : Mode (Z.tests F).M) :
    let D := tested (Z.tests F).M d hp
    let P := (Z.tests F).sampler
    (∫ x, cost D P (descriptor d h) h m x ∂Measure.pi (raw P.primary))≤10*(choice Z.plan j).scale*Z.calibration.delta*ν
end
end Lax641446.EndpointCosts
