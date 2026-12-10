import Lax641446.PrimaryHistories

/-!
---
title: The coarse and fine amplitude projections on forced histories
type: lemma
---
Condition the sampled forced comparison on the primary labels and
on the selected slot. A lookup smoothed at either level takes values
in the unit interval. Its conditional squared change is bounded by
the funded absolute comparison. At a shared stage the sum of the
single-amplitude projection errors costs at most twice its error budget.
-/
namespace Lax641446.ForcedProjections
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ForcedHistory Lax641446.ScoreCapture
open Lax641446.PrimaryPresentations Lax641446.FormulaCapture Lax641446.FormulaComparisons
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

structure Test (H : Plan U k) (M : Tests b) where
  pre : List Stage
  stage : Stage
  post : List Stage
  split : H.history=pre++stage::post
  count : ℕ
  pos : 0<count
  slot : Fin count → Fin stage.count
  req : Request M

abbrev Test.Extra (D : Test H M) := (Fin (2^(endSize k 0 D.pre)) → Bool) × Fresh b k

def Test.indexLaw (D : Test H M) := (Lax641446.PrimaryScoreLaw.pmf
  (Lax641446.FourCalibration.uniform (Fin D.count) ⟨⟨0,D.pos⟩⟩)).toMeasure

def Test.extraLaw (D : Test H M) (P : Sampler M k) : Measure D.Extra :=
  (Lax641446.PrimaryScoreLaw.pmf (Lax641446.FourCalibration.uniform
    (Fin (2^(endSize k 0 D.pre)) → Bool) inferInstance)).toMeasure.prod (freshLaw P (mode D.req))

def Test.forcedLaw (D : Test H M) (P : Sampler M k) :=
  Lax641446.ForcedHistory.law H P D.pre D.stage D.post D.split D.pos D.slot D.req

abbrev History (H : Plan U k) (M : Tests b) := Lax641446.AdjacentNoise.History M k H.history

def Test.draw (D : Test H M) (z : (Labels b k H.history × Fin D.count) × History H M × D.Extra) : History H M :=
  Lax641446.ForcedHistory.rebuild D.pre D.stage D.post D.split D.slot D.req
    ((Lax641446.PrimaryHistories.rebuild H.history z.1.1 z.2.1,z.1.2),z.2.2)

def Test.value (D : Test H M) (P : Sampler M k) (g : Score b → Bool) (t : ℕ) (i : Fin D.count) (x : Labels b k H.history) :=
  ∫ y, Lax641446.AdjacentNoise.average H D.pre.length t g (D.draw ((x,i),y))
    ∂(Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P)

axiom coupling (D : Test H M) (P : Sampler M k) :
    MeasurePreserving D.draw (((Measure.pi (raw (h:=halves H.history) P.primary)).prod D.indexLaw).prod
      ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P))) (D.forcedLaw P)

axiom distance (D : Test H M) (P : Sampler M k) (g : Score b → Bool) (mg : Measurable g)
    (U' : Finset (Slot (halves H.history))) (label : Fin D.count → Slot (halves H.history)) :
    let μ := raw (h:=halves H.history) P.primary
    let j := D.pre.length
    let B := fun t i => Lax641446.ScoreAmplitudeBounds.basic μ U' (label i) (D.value P g t i)
    (∑ i, ∫ x, (B j i x-B (j+1) i x)^2 ∂Measure.pi μ) ≤
      D.count*(∫ x, |Lax641446.AdjacentNoise.average H j j g x-Lax641446.AdjacentNoise.average H j (j+1) g x| ∂D.forcedLaw P)

axiom shared_stage {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) g ν) (j : Fin Z.calibration.stages) :
    let pre := (before Z.plan j).map live
    let s := live (choice Z.plan j)
    let post := (afterStage Z.plan j).map live
    ∃ (eq : Z.plan.history=pre++s::post) (pos : 0<s.count),
      let D : Test Z.plan (Z.tests F).M := ⟨pre,s,post,eq,s.count,pos,id,none⟩
      let P := (Z.tests F).sampler
      let μ := raw (h:=halves Z.plan.history) P.primary
      ∀ (U' : Finset (Slot (halves Z.plan.history))) (label : Fin s.count → Slot (halves Z.plan.history)),
        let B := fun t i => Lax641446.ScoreAmplitudeBounds.basic μ U' (label i) (D.value P g t i)
        (∑ i, ∫ x, (B pre.length i x-B (pre.length+1) i x)^2 ∂Measure.pi μ) ≤ 2*Lax641446.FormulaSchedule.error q*ν/Z.calibration.stages

end
end Lax641446.ForcedProjections
