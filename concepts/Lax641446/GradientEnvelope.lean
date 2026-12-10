import Lax641446.GradientChain
import Lax641446.SharedStages

/-!
---
title: Conditional variation and the exceptional clipping event
type: lemma
---
Fix all primary programs and the frozen amplitudes. Take the largest
conditional total gradient over the levels and average it again on the
frozen slots. Both quantities have the same mean. The terminal
variation and the adjacent comparison errors bound the probability
that either exceeds the clipping threshold.
-/
namespace Lax641446.GradientEnvelope
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.FormulaComparisons Lax641446.ScoreAmplitudeBounds Lax641446.ScoreMarginals
open Lax641446.ScoreStageOrientation Lax641446.GradientChain Lax641446.PrimaryPresentations
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

def fixed (js : List Stage) : Finset (Coord (halves js)) := Finset.univ.filter fun c => c.1 ∈ Lax641446.SharedStages.exterior js

def conditional (H : Plan U k) (P : Sampler M k) (S : Finset (Coord (halves H.history)))
    (f : Lax641446.FrozenScoreExperiment.Sample M k 0 H.history → ℝ) :=
  reveal (raw P.primary) S (fun x => ∫ y, f (rebuild H.history x y) ∂Lax641446.FrozenScoreExperiment.law P 0 H.history)

def upper (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (x : Labels b k H.history) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (U.stages+1) => conditional H P (background (Lax641446.SharedStages.exterior H.history))
    (fun y => normOne (vector (M:=M) H h i.val y)) x)

def outer (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) :=
  reveal (raw P.primary) (fixed H.history) (upper H P h)

def kept (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (B : ℝ) :=
  {x | upper H P h x≤B ∧ outer H P h x≤B}

axiom means {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let μ := Measure.pi (raw (h:=halves H.history) P.primary)
    let u := upper H P h
    let v := outer H P h
    Measurable u ∧ Measurable v ∧ Integrable u μ ∧ Integrable v μ ∧
      (∀ x, 0≤u x ∧ 0≤v x) ∧ (∫ x, v x ∂μ)=(∫ x, u x ∂μ) ∧
      (∫ x, u x ∂μ)≤(Lax641446.FormulaSchedule.T q+1)*ν

axiom cutoff {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν)
    (B : ℝ) (hB : 0<B) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let μ := Measure.pi (raw (h:=halves H.history) P.primary)
    let A := kept H P h B
    MeasurableSet A ∧ μ.real Aᶜ ≤ 2*(Lax641446.FormulaSchedule.T q+1)*ν/B ∧
      ∀ x y, splice (background (Lax641446.SharedStages.exterior H.history)) x y ∈ A ↔ x ∈ A

end
end Lax641446.GradientEnvelope
