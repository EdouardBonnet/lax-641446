import Lax641446.VerticalBudget
import Lax641446Proofs.VerticalMatch
import Lax641446Proofs.ExteriorHistories

namespace Lax641446Proofs.VerticalBudget
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.DeletedOrientation Lax641446.MatchedBudget Lax641446.MatchedGradients Lax641446.MarkedTrials
open Lax641446.PrimaryPresentations Lax641446.PrimaryHistories Lax641446.ScoreMarginals Lax641446.GradientEnvelope
open Lax641446.FormulaCapture Lax641446.WidthThreshold Lax641446.ScoreStageOrientation Lax641446.ScoreCapture
open Lax641446.VerticalBudget Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

theorem envelope (H : Plan U k) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (t : Fin (U.stages+1)) (x) :
    conditional H P (fixed H.history) (fun y => normOne (vector (M:=M) H h t.val y)) x≤outer H P h x := by
  let η := raw (h:=halves H.history) P.primary
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let A := fixed H.history
  let S := Lax641446.ScoreAmplitudeBounds.background (Lax641446.SharedStages.exterior H.history)
  let N := fun (i : Fin (U.stages+1)) y => normOne (vector (M:=M) H h i.val y)
  let f := fun i z => ∫ y, N i (Lax641446.PrimaryHistories.rebuild H.history z y) ∂ρ
  let g := fun i => reveal η S (f i)
  let V := upper H P h
  have pr : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have rk i : Regular (N i) := Lax641446Proofs.GradientEnvelope.norm_regular _ (Lax641446Proofs.GradientChain.vector_regular H P h mh i.val)
  have rf i : Regular (f i) := Lax641446Proofs.HistoryGradients.average_regular ρ ((rk i).comp (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable)
  have rg i : Regular (g i) := Lax641446Proofs.ScoreMarginals.regular_reveal η S (rf i)
  have incl : A⊆S := fun c hc => Finset.mem_union_right _ hc
  have tower : reveal η A (g t) x=conditional H P A (N t) x := by
    have law := Lax641446Proofs.ScoreMarginals.commute η A S (f t) (rf t).1 (rf t).2.choose (rf t).2.choose_spec
    rw [Finset.inter_eq_left.mpr incl] at law
    exact congrFun law x
  have step (i) (z) : g i z≤V z := Finset.le_sup' (fun s => g s z) (Finset.mem_univ i)
  have pos (i) (z) : 0≤g i z := integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have rv : Regular V := by
    have eq : V=Finset.univ.sup' Finset.univ_nonempty g := funext fun _ => (Finset.sup'_apply ..).symm
    refine ⟨eq ▸ Finset.measurable_sup' Finset.univ_nonempty (fun i _ => (rg i).1),∑ i, |(rg i).2.choose|,fun z => ?_⟩
    rw [abs_of_nonneg ((pos t z).trans (step t z))]
    apply Finset.sup'_le _ _
    intro i _
    exact ((le_abs_self _).trans ((rg i).2.choose_spec z)).trans ((le_abs_self _).trans (Finset.single_le_sum (fun v _ => abs_nonneg ((rg v).2.choose)) (Finset.mem_univ i)))
  let splice' := fun y => splice A x y
  have sp : Measurable splice' := (Lax641446Proofs.ScoreMarginals.measurable_splice A).comp (measurable_const.prodMk measurable_id)
  rw [←tower]
  exact integral_mono (((rg t).comp sp).integrable (Measure.pi η)) ((rv.comp sp).integrable _) (fun y => step t (splice' y))

/--
---
conclusion: Lax641446.VerticalBudget.payment
---
Integrate the labelwise hit estimate while holding the frozen exterior
fixed. Conditional total variation at this level is bounded by the
exterior envelope by the tower rule. The mean marked mass is at most
the match probability times the stage error, so dividing by that
probability pays for the entire exceptional contribution.
-/
theorem payment {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j) (hp : 0<(choice Z.plan j).batch) :
    let M := (Z.tests F).M
    let P := (Z.tests F).sampler
    let η := raw (h:=halves Z.plan.history) P.primary
    let D := full M d hp
    let e := error d hp P h
    Measurable e ∧ Integrable e (Measure.pi η) ∧ (∀ x, 0≤e x) ∧ (∫ x, e x ∂Measure.pi η)≤Z.calibration.delta*ν ∧
    ∀ (v : Vertical M) x, reveal η (fixed Z.plan.history) (Lax641446.VerticalMatch.forced D P (split M d hp) v (descriptor d h) h) x
      ≤2*target M v*outer Z.plan P h x+e x := by
  let H := Z.plan
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let Δ := (Z.calibration.delta:ℝ)
  let D := full M d hp
  let cnt := Lax641446.MatchedBudget.split M d hp
  let β := beta M (2^(endSize Z.calibration.common.queries 0 D.pre)) D.stage.rate
  let A := fixed H.history
  let η := raw (h:=halves H.history) P.primary
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let K := fun y => normOne (vector (M:=M) H h (D.pre.length+1) y)
  let B := markedMass D cnt h
  let e := error d hp P h
  have pr : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  obtain ⟨_,pay⟩ := Lax641446Proofs.MatchedBudget.payment Z F h mh ν hn low d
  have pos : 0<β := pay.1
  have mb : (∫ y, B y ∂ρ)≤β*Δ*ν := pay.2.2
  have rb : Regular B := Lax641446Proofs.VerticalMatch.marked_regular D P cnt h mh
  have rk : Regular K := Lax641446Proofs.GradientEnvelope.norm_regular _ (Lax641446Proofs.GradientChain.vector_regular H P h mh _)
  have re : Regular e := (Lax641446Proofs.GradientEnvelope.conditional_reg H P A B rb).scale (1/β)
  have bpos y : 0≤B y := Finset.sum_nonneg fun c _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  refine ⟨re.1,re.integrable _,fun x => mul_nonneg (by positivity : 0≤1/β) (integral_nonneg fun _ => integral_nonneg fun _ => bpos _),?_,?_⟩
  · change (∫ x, (1/β)*conditional H P A B x ∂Measure.pi η)≤Δ*ν
    rw [integral_const_mul,Lax641446Proofs.GradientEnvelope.conditional_mean H P A B rb]
    refine (mul_le_mul_of_nonneg_left mb (by positivity : 0≤1/β)).trans_eq ?_
    field_simp
  · intro v x
    let α := 2*target M v
    let g := fun y => α*K y+(1/β)*B y
    let f := Lax641446.VerticalMatch.forced D P cnt v (descriptor d h) h
    have rg : Regular g := Lax641446Proofs.GradientEnvelope.regular_add (rk.scale α) (rb.scale (1/β))
    let back := fun z : Labels _ _ H.history => ∫ y, g (Lax641446.PrimaryHistories.rebuild H.history z y) ∂ρ
    have rr : Regular back := Lax641446Proofs.HistoryGradients.average_regular ρ (rg.comp (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable)
    let σ := descriptor (M:=M) d h
    have stable := Lax641446Proofs.DeletedOrientation.stable d P h mh
    have pwise (z) : f z≤back z := Lax641446Proofs.VerticalMatch.conditional D P cnt hp v σ stable.1
      (fun i y v => (stable.2 i y v).2) h mh pos z
    have plus (z) : 0≤f z := div_nonneg (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Lax641446Proofs.FiniteWeights.indicator_nonneg _)))) (Nat.cast_nonneg _)
    let sp := fun y => splice A x y
    have spm : Measurable sp := (Lax641446Proofs.ScoreMarginals.measurable_splice A).comp (measurable_const.prodMk measurable_id)
    have bound : reveal η A f x≤conditional H P A g x :=
      integral_mono_of_nonneg (.of_forall fun y => plus (sp y)) ((rr.comp spm).integrable _) (.of_forall fun y => pwise (sp y))
    let μ := Lax641446.ExteriorHistories.law H P x
    have mupr : IsProbabilityMeasure μ := (Lax641446Proofs.ExteriorHistories.history H P x).1
    have cond {f'} (r : Regular f') := (Lax641446Proofs.ExteriorHistories.expectation H P f' r.1 r.2.choose r.2.choose_spec).1 x
    rw [←cond rg] at bound
    change _≤∫ y, α*K y+(1/β)*B y ∂μ at bound
    rw [integral_add ((rk.integrable μ).const_mul α) ((rb.integrable μ).const_mul (1/β)),integral_const_mul,integral_const_mul,cond rk,cond rb] at bound
    have t : D.pre.length+1<Z.calibration.stages+1 := by change (pre H j).length+1<Z.calibration.stages+1; rw [d.time]; exact Nat.succ_lt_succ j.isLt
    have env : conditional H P A K x≤outer H P h x := envelope H P h mh ⟨_,t⟩ x
    have coef : 0≤α := mul_nonneg (by norm_num : (0:ℝ)≤2) (Lax641446Proofs.WidthThreshold.target_nonneg M v)
    exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left env coef) (le_refl _))

end
end Lax641446Proofs.VerticalBudget
