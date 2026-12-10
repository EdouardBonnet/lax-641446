import Lax641446.HistoryGradients
import Lax641446.FormulaComparisons

/-!
---
title: The common gradient sequence and the deleted-subbatch orientations
type: theorem
---
For each labelled history use one gradient vector at each level. Its
fine coordinates in one comparison become the preceding coordinates in
the next. Orient each parent by the gradient of the score after removal
of the tested subbatch. The expected orientation defects telescope
against the funded final variation and the 2 comparison costs per stage.
-/
namespace Lax641446.GradientChain
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing Lax641446.HistoryGradients
open Lax641446.HistoryProjection Lax641446.CumulativeComparison Lax641446.ScoreStageOrientation
open Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.PresentedTrials Lax641446.FormulaComparisons
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

def count (k : ℕ) (js : List Stage) (t : ℕ) := 2^(Lax641446.HistoryVariation.sizeAt k 0 js t)-1+1

def normalize (n : ℕ) : Fin (2^n) ≃ Fin (2^n-1+1) :=
  finCongr (by have h : 0<2^n := Nat.pow_pos (by decide); omega)

def label (js : List Stage) (t : ℕ) (z : WorldPair M k js) (w : Assignment b) : Fin (count k js t) :=
  normalize _ (cell (Lax641446.HistoryVariation.levelNames Fin.elim0 js t z.1.2) w)

def vector (H : Plan U k) (h : Score b → Bool) (t : ℕ) :=
  average (k:=k) H.radius t (base (M:=M) H.history t t) (label H.history t) h

axiom marked (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (j : ℕ) (mark : Fin (count k H.history (j+1)) → Set (Lax641446.FrozenScoreExperiment.Sample M k 0 H.history)) :
    (∑ i, ∫ x in mark i, |vector (M:=M) H h (j+1) x i| ∂Lax641446.FrozenScoreExperiment.law P 0 H.history) ≤
      Lax641446.HistoryVariation.variation H P j (fun i => Prod.fst ⁻¹' mark i) h

abbrev pre (H : Plan U k) (j : Fin U.stages) := (before H j).map live
abbrev stage (H : Plan U k) (j : Fin U.stages) := live (choice H j)
abbrev post (H : Plan U k) (j : Fin U.stages) := (afterStage H j).map live

structure Frame (H : Plan U k) (j : Fin U.stages) : Prop where
  split : H.history=pre H j++stage H j::post H j
  time : (pre H j).length=j.val
  fine : 2^(nextSize k (endSize k 0 (pre H j)) (stage H j))=count k H.history (j+1)
  old : 2^(endSize k 0 (pre H j))-1+1=count k H.history j
  fits : (choice H j).batch≤(stage H j).count

variable {H : Plan U k} {j : Fin U.stages}

def Frame.parent (d : Frame H j) (i : Fin (count k H.history (j+1))) : Fin (count k H.history j) :=
  (parentIndex k (pre H j) (stage H j) (i.cast d.fine.symm)).cast d.old

def Frame.deleted (d : Frame H j) (h : Score b → Bool) :=
  let c := refined (M:=M) (k:=k) H.history (pre H j) (stage H j) (post H j) d.split
  let B := coarse H.history (pre H j) (stage H j) (post H j) d.split (some (Lax641446.ProjectionBudget.subbatch (choice H j) d.fits))
  fun x (i : Fin (count k H.history j)) =>
    average H.radius j B (fun z w => parentIndex k (pre H j) (stage H j) (c z w)) h x (i.cast d.old.symm)

axiom orientation {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν) :
    let H := Z.plan
    let μ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 H.history
    let K := vector (M:=(Z.tests F).M) H h
    ∃ d : ∀ j, Frame H j,
      (∫ x, normOne (K Z.calibration.stages x) ∂μ)≤Lax641446.FormulaSchedule.T q*ν ∧
      (∀ (j : Fin Z.calibration.stages) (p : Lax641446.FrozenScoreExperiment.Sample (Z.tests F).M Z.calibration.common.queries 0 H.history → Fin (count _ H.history j) → ℝ),
        p=K j ∨ p=(d j).deleted (M:=(Z.tests F).M) h →
        let e := fun x => normOne (fun i => group (d j).parent (K (j+1) x) i-p x i)
        Integrable e μ ∧ (∫ x, e x ∂μ)≤ν/Z.calibration.stages) ∧
      (∑ j : Fin Z.calibration.stages, ∫ x, Lax641446.ScoreStageOrientation.defect (d j).parent (K (j+1) x) ((d j).deleted (M:=(Z.tests F).M) h x) ∂μ)
        ≤(Lax641446.FormulaSchedule.T q+3)*ν
end
end Lax641446.GradientChain
