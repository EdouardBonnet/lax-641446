import Lax641446.FormulaComparisons
import Lax641446.PrimaryPresentations

/-!
---
title: The captured amplitude for any fixed choice of frozen halves
type: lemma
---
The primary score is invariant under permutations of slots within each
stage. Reindexing both the predicate and amplitude of every slot takes
any prescribed frozen halves to any others. Their captured energies
are consequently equal to the energy averaged over random halves.
-/
namespace Lax641446.FrozenCapture
open MeasureTheory Lax641446.ScoreFreezing Lax641446.ScoreCapture Lax641446.ScoreMarginals
open Lax641446.PrimaryScoreCoordinates Lax641446.RoundedScores Lax641446.ExteriorSelection
open Lax641446.FiniteWeights Lax641446.FormulaSchedule Lax641446.FormulaComparisons
noncomputable section
variable {b n : ℕ} {h : Fin n → ℕ}

def fixed (P : Law (Predicate b)) (f : Sample b h → ℝ) (u : (j : Fin n) → Half (h j)) :=
  ∑ i : Slot h, ∫ x, (reveal (entry P) (both (frozen u) i) f x-reveal (entry P) (present (frozen u) i) f x)^2 ∂Measure.pi (entry P)

axiom invariant (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (s : Fin n → ℝ) (stage : ∀ i, ss.get (e i)=s i.1) (g : Score b → ℝ) (u : (j : Fin n) → Half (h j)) :
    captured (entry P) (fun x => g (score ss e x))=fixed P (fun x => g (score ss e x)) u

axiom source {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (g : Score (Z.tests F).bits → Bool) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) g ν) :
    let js := Z.plan.history
    let P := Lax641446.DemandTemplate.predicateLaw (Z.tests F).publicSeeds.positive (Z.tests F).publicSeeds.primary
    ∃ e : Slot (Lax641446.FormulaCapture.halves js) ≃ Fin (Lax641446.FormulaDemand.scales Z.plan).length,
      (∀ i, (Lax641446.FormulaDemand.scales Z.plan).get (e i)=(js.get i.1).scale) ∧
      ∀ u, Lax641446.FormulaSchedule.capture q*ν≤fixed P (fun x => indicator (g (score (Lax641446.FormulaDemand.scales Z.plan) e x))) u

axiom labelled {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (low : Estimates Z.plan (Z.tests F) g (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) g)) :
    let E := Z.tests F
    let js := Z.plan.history
    let ss := Lax641446.FormulaDemand.scales Z.plan
    let ν := Lax641446.FormulaHistory.variance E (Z.grid F) g
    let μ := Lax641446.PrimaryPresentations.raw (h:=Lax641446.FormulaCapture.halves js) E.sampler.primary
    let read := Lax641446.PrimaryPresentations.applyEach (Lax641446.PrimaryPresentations.read (h:=Lax641446.FormulaCapture.halves js) (Lax641446.ScoreCells.Program.eval (b:=E.bits) (k:=Z.calibration.common.queries)))
    ∃ e : Slot (Lax641446.FormulaCapture.halves js) ≃ Fin ss.length, (∀ i, ss.get (e i)=(js.get i.1).scale) ∧
      ∀ u, let U := frozen u
           let f := fun x => indicator (g (score ss e (read x)))
           (∀ x, Lax641446.ScoreAmplitudeBounds.localEnergy μ U f x≤1/4) ∧
           (∫ x, Lax641446.ScoreAmplitudeBounds.localEnergy μ U f x ∂Measure.pi μ)≤ν ∧
           Lax641446.FormulaSchedule.capture q*ν≤∑ i : Slot (Lax641446.FormulaCapture.halves js), ∫ x,
             (reveal μ (both U i) (Lax641446.ScoreAmplitudeBounds.basic μ U i f) x)^2 ∂Measure.pi μ

end
end Lax641446.FrozenCapture
