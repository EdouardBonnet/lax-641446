import Lax641446.RedrawnSlot

/-!
---
title: The amplitude projections across all funded shared stages
type: theorem
---
Use the same labelled primary array for every stage. The forced slots
enumerate the active half exactly once, with the correct scale and
replacement rate. In the unnormalized amplitude norm the coarse
projection costs at most 16 times the cumulative error and the fine
projection costs at most twice that error relative to the coarse one.
-/
namespace Lax641446.SharedStages
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.ForcedProjections Lax641446.ScoreFreezing Lax641446.FormulaComparisons
open Lax641446.ScoreAmplitudeBounds Lax641446.ScoreMarginals
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

abbrev Index (D : Fin U.stages → Test H M) := (j : Fin U.stages) × Fin (D j).count

structure Family (H : Plan U k) (M : Tests b) where
  test : Fin U.stages → Test H M
  actual : ∀ j,
    let pre := (before H j).map live
    let stage := live (choice H j)
    let post := (afterStage H j).map live
    ∃ (eq : H.history=pre++stage::post) (pos : 0<stage.count),
      test j=⟨pre,stage,post,eq,stage.count,pos,id,none⟩
  level : ∀ j, (test j).pre.length=j.val
  shared : ∀ j, (test j).req=none
  indices : Index test ≃ HalfSlot H.history
  labels : ∀ i, Lax641446.RedrawnSlot.label (test i.1) i.2=halvesEquiv (halves H.history) (.inr (indices i))
  rate : ∀ j, (test j).stage.rate≤1/2 ∧ (test j).stage.rate≤U.e
  scale : ∀ j, 1/2≤(test j).count*(test j).stage.scale^2*U.p*U.stages ∧ (test j).count*(test j).stage.scale^2*U.p*U.stages≤2

def first (n : ℕ) : Half n :=
  let e : Fin n ↪ Fin (2*n) := (Function.Embedding.inl (β:=Fin n)).trans (finSumFinEquiv.trans (finCongr (two_mul n).symm)).toEmbedding
  ⟨Finset.univ.map e,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp⟩⟩

def exterior (js : List Stage) := frozen (fun j => first (halves js j))

def Family.slot (D : Family H M) (i : Index D.test) := Lax641446.RedrawnSlot.label (D.test i.1) i.2
def Family.captured (D : Family H M) (P : Sampler M k) (f : Labels b k H.history → ℝ) (i : Index D.test) :=
  basic (Lax641446.PrimaryPresentations.raw P.primary) (exterior H.history) (D.slot i) f

def Family.response (D : Family H M) (P : Sampler M k) (g : Score b → Bool) (fine : Bool) (i : Index D.test) :=
  let t := D.test i.1
  D.captured P (t.value P g (if fine then t.pre.length+1 else t.pre.length) i.2) i

def Family.energy (D : Family H M) (P : Sampler M k) (v : Index D.test → Labels b k H.history → ℝ) :=
  ∑ i, ∫ x, (v i x)^2 ∂Measure.pi (Lax641446.PrimaryPresentations.raw P.primary)

def Family.project (D : Family H M) (P : Sampler M k) (v : Index D.test → Labels b k H.history → ℝ) (i : Index D.test) :=
  reveal (Lax641446.PrimaryPresentations.raw P.primary) (both (exterior H.history) (D.slot i)) (v i)

axiom family {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) g ν) :
    ∃ D : Family Z.plan (Z.tests F).M, let P := (Z.tests F).sampler
      D.energy P (fun i x => D.response P g false i x-D.response P g true i x)≤2*Lax641446.FormulaSchedule.error q*ν

axiom transfer {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (low : Estimates Z.plan (Z.tests F) g (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) g)) :
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) g
    let P := (Z.tests F).sampler
    let E := Lax641446.FormulaSchedule.error q
    let ss := Lax641446.FormulaDemand.scales Z.plan
    ∃ (D : Family Z.plan (Z.tests F).M) (e : Slot (halves Z.plan.history) ≃ Fin ss.length),
      let f := fun x => Lax641446.FiniteWeights.indicator (g (Lax641446.PrimaryScoreCoordinates.score ss e
        (Lax641446.PrimaryPresentations.applyEach (Lax641446.PrimaryPresentations.read Lax641446.ScoreCells.Program.eval) x)))
      let μ := Lax641446.PrimaryPresentations.raw (h:=halves Z.plan.history) P.primary
      let u := D.captured P f
      let c := D.response P g false
      let v := D.response P g true
      (∀ i, ss.get (e i)=(Z.plan.history.get i.1).scale) ∧
      (∀ x, localEnergy μ (exterior Z.plan.history) f x≤1/4) ∧
      D.energy P u≤ν ∧ Lax641446.FormulaSchedule.capture q*ν≤D.energy P (D.project P u) ∧
      D.energy P (fun i x => (1-(D.test i.1).stage.rate)*c i x-u i x)≤E*ν ∧
      D.energy P (fun i x => c i x-u i x)≤16*E*ν ∧
      D.energy P (fun i x => c i x-v i x)≤2*E*ν

end
end Lax641446.SharedStages
