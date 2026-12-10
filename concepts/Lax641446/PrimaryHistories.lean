import Lax641446.FrozenCapture

/-!
---
title: Coupling primary projections to the sampled replacement history
type: lemma
---
Give each primary program and amplitude its original labelled coordinate.
Use independent histories for the remaining trial choices. This produces
the original frozen and processed histories, and recovers the initial
score pointwise. Averaging over these choices transfers the cumulative
error to the same coordinates as the captured amplitude.
-/
namespace Lax641446.PrimaryHistories
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreCapture Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.PresentedTrials Lax641446.PrimaryPresentations
open Lax641446.ExteriorSelection Lax641446.FormulaCapture Lax641446.FiniteWeights
open Lax641446.PrimaryScoreCoordinates Lax641446.FormulaComparisons
noncomputable section
variable {b k : ℕ} {M : Tests b}

abbrev HalfSlot (js : List Stage) := (j : Fin js.length) × Fin (halves js j)
abbrev Labels (b k : ℕ) (js : List Stage) := (c : Coord (halves js)) → Input (Program b k) c.2

def halvesEquiv {n : ℕ} (h : Fin n → ℕ) :
    ((j : Fin n) × Fin (h j)) ⊕ ((j : Fin n) × Fin (h j)) ≃ Slot h :=
  (Equiv.sigmaSumDistrib (fun j => Fin (h j)) (fun j => Fin (h j))).symm.trans
    (Equiv.sigmaCongrRight fun j => finSumFinEquiv.trans (finCongr (two_mul (h j)).symm))

def withPrimary : (l : ℕ) → (js : List Stage) → (HalfSlot js → Program b k × ℝ) →
    World M k l js → World M k l js
  | _, [], _, x => x
  | l, s::js, z, x =>
    (fun i => (z ⟨0,i⟩,(x.1 i).2), withPrimary (nextSize k l s) js (fun i => z ⟨i.1.succ,i.2⟩) x.2)

def rebuild (js : List Stage) (x : Labels b k js) (y : Lax641446.FrozenScoreExperiment.Sample M k 0 js) :
    Lax641446.FrozenScoreExperiment.Sample M k 0 js :=
  let v := fun i : Slot (halves js) => (x (i,false),x (i,true))
  let i := halvesEquiv (halves js)
  (withPrimary 0 js (fun z => v (i (.inl z))) y.1, withPrimary 0 js (fun z => v (i (.inr z))) y.2)

axiom coupling (P : Sampler M k) (js : List Stage) :
    MeasurePreserving (Function.uncurry (rebuild (M:=M) js))
      ((Measure.pi (raw (h:=halves js) P.primary)).prod (Lax641446.FrozenScoreExperiment.law P 0 js))
      (Lax641446.FrozenScoreExperiment.law P 0 js)

axiom initial (js : List Stage) (ss : List ℝ) (e : Slot (halves js) ≃ Fin ss.length)
    (same : ∀ i, ss.get (e i)=(js.get i.1).scale) (x : Labels b k js)
    (y : Lax641446.FrozenScoreExperiment.Sample M k 0 js) :
    Lax641446.FrozenScoreExperiment.score Fin.elim0 js 0 (rebuild js x y) =
      score ss e (applyEach (read Program.eval) x)

def averaged {U : Lax641446.ScoreFunding.Parameters} (H : Lax641446.FundedHistory.Plan U k)
    (P : Sampler M k) (j : ℕ) (g : Score b → Bool) (x : Labels b k H.history) :=
  ∫ y, Lax641446.CumulativeComparison.smoothed H j g (rebuild H.history x y)
    ∂Lax641446.FrozenScoreExperiment.law P 0 H.history

axiom approximation {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (low : Estimates Z.plan (Z.tests F) g ν)
    (e : Slot (halves Z.plan.history) ≃ Fin (Lax641446.FormulaDemand.scales Z.plan).length)
    (same : ∀ i, (Lax641446.FormulaDemand.scales Z.plan).get (e i)=(Z.plan.history.get i.1).scale)
    (j : Fin Z.calibration.stages) :
    let μ := raw (h:=halves Z.plan.history) (Z.tests F).sampler.primary
    let f := fun x => indicator (g (score (Lax641446.FormulaDemand.scales Z.plan) e (applyEach (read Program.eval) x)))
    (∫ x, (f x-averaged Z.plan (Z.tests F).sampler j g x)^2 ∂Measure.pi μ) ≤ Lax641446.FormulaSchedule.error q*ν/Z.calibration.stages

axiom projection_error {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (low : Estimates Z.plan (Z.tests F) g ν)
    (e : Slot (halves Z.plan.history) ≃ Fin (Lax641446.FormulaDemand.scales Z.plan).length)
    (same : ∀ i, (Lax641446.FormulaDemand.scales Z.plan).get (e i)=(Z.plan.history.get i.1).scale)
    (U : Finset (Slot (halves Z.plan.history))) (S : Fin Z.calibration.stages → Finset (Slot (halves Z.plan.history))) :
    let μ := raw (h:=halves Z.plan.history) (Z.tests F).sampler.primary
    let f := fun x => indicator (g (score (Lax641446.FormulaDemand.scales Z.plan) e (applyEach (read Program.eval) x)))
    let d := fun (j : Fin Z.calibration.stages) i x => Lax641446.ScoreAmplitudeBounds.basic μ U i f x -
      Lax641446.ScoreAmplitudeBounds.basic μ U i (averaged Z.plan (Z.tests F).sampler j g) x
    (∑ j : Fin Z.calibration.stages, ∑ i ∈ S j, ∫ x, (d j i x)^2 ∂Measure.pi μ) ≤ Lax641446.FormulaSchedule.error q*ν

end
end Lax641446.PrimaryHistories
