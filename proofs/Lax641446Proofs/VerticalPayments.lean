import Lax641446.VerticalPayments
import Lax641446Proofs.VerticalLaw

namespace Lax641446Proofs.VerticalPayments
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu Lax641446.AdaptiveSlot
open Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.WidthThreshold Lax641446.SignedLookups
open Lax641446.PrimaryHistories Lax641446.PrimaryPresentations Lax641446.EntropyRounding Lax641446.ExteriorPaths
open Lax641446.GradientEnvelope Lax641446.FormulaCapture Lax641446.VerticalLaw
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
set_option maxHeartbeats 600000

/--
---
conclusion: Lax641446.VerticalPayments.bound
---
Integrate the absolute path estimate on the conditional path law.
Independent resampling of time changes the path integral into its
ordinary hit-gradient expectation, controlled by the vertical match
payment. Each coarse endpoint costs one stage error after division by
the stage scale. The marked-gradient error occurs twice.
-/
theorem bound {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (lowCut : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) :
    let M := (Z.tests F).M
    let D := tested M d hp
    let P := (Z.tests F).sampler
    let η := Measure.pi (raw (h:=halves Z.plan.history) P.primary)
    let w := width D P (descriptor d h) h
    ∃ e : Vertical M → Labels _ _ Z.plan.history → ℝ, ∀ v,
      Integrable (e v) η ∧ (∀ x, 0≤e v x) ∧ (∫ x, e v x ∂η)≤4*Z.calibration.delta*ν ∧
        ∀ x, mean (vertical M v) (fun r => |w x r|)≤4*target M v*outer Z.plan P h x+e v x := by
  let H := Z.plan
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let D := tested M d hp
  let η := Measure.pi (raw (h:=halves H.history) P.primary)
  let σ := descriptor (M:=M) d h
  let s := D.stage.scale
  let Δ := (Z.calibration.delta:ℝ)
  let V := outer H P h
  let R := Lax641446.VerticalBudget.error d hp P h
  let μ := fun v => pathLaw D P (.inl v)
  let live := fun (v : Vertical M) => Lax641446.ForcedPathLaw.rebuild D (.inl v) σ
  let rt := Lax641446.ForcedPathLaw.retime D
  let e := fun (v : Vertical M) (a : Bool) (z : Lax641446.ForcedPathLaw.Sample D) =>
    difference H j h (live v (rt z (if a then 1 else 0)))
  let E := fun v a x => ∫ z, e v a z ∂μ v x
  let err := fun v x => (E v false x+E v true x)/s+2*R x
  have seq : H.choices.reverse=before H j++choice H j::afterStage H j := by
    simp only [before,choice,afterStage,List.getElem_cons_drop,List.take_append_drop]
  have sc : 0<s := by
    change (0:ℝ)<((choice H j).scale:ℝ)
    exact_mod_cast (Lax641446Proofs.FundedHistory.at_stage H _ _ _ seq).scale_pos
  have ms := (Lax641446Proofs.DeletedOrientation.stable d P h mh).1
  have pi : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (raw (h:=halves H.history) P.primary)))
  have tm : D.pre.length=j.val := d.time
  have rate := Lax641446Proofs.VerticalBudget.payment Z F h mh ν hn lowCut d hp
  have ei (v a) : Regular (e v a) := by
    have cn := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j j h mh
    have fn' := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j (j+1) h mh
    have df : Regular (difference (M:=M) H j h) := ⟨continuous_abs.measurable.comp (cn.1.sub fn'.1),1,fun y => by
      simp only [difference,abs_abs]
      exact abs_sub_le_iff.mpr ⟨by linarith [(cn.2 y).2,(fn'.2 y).1],by linarith [(cn.2 y).1,(fn'.2 y).2]⟩⟩
    exact (df.comp (Lax641446Proofs.ForcedPathLaw.rebuild_m D P (.inl v) σ ms)).comp
      ((Lax641446Proofs.ForcedPathLaw.retime_m D).comp (measurable_id.prodMk measurable_const))
  have pμ v x : IsProbabilityMeasure (μ v x) := (Lax641446Proofs.ExteriorPaths.retime D P (.inl v) x).1
  have rr v a := Lax641446Proofs.ExteriorPaths.average D P (.inl v) (e v a) (ei v a).1 (ei v a).2.choose (ei v a).2.choose_spec
  have nonneg v a x : 0≤E v a x := integral_nonneg (fun z => abs_nonneg _)
  have Eint v a : Integrable (E v a) η := by
    let C := (ei v a).2.choose
    refine (show Regular (E v a) from ⟨(rr v a).2.1,C,fun x => ?_⟩).integrable _
    exact (abs_integral_le_integral_abs (f:=e v a) (μ:=μ v x)).trans
      ((integral_mono ((ei v a).integrable _).abs (integrable_const C) (ei v a).2.choose_spec).trans_eq (by simp [C]))
  have Ecost v a : (∫ x, E v a x ∂η)≤s*Δ*ν :=
    (rr v a).2.2.le.trans ((Lax641446Proofs.ForcedPathLaw.costs Z F h mh ν hn lowCut d good hp (.inl v)).2 a)
  refine ⟨err,fun v => ?_⟩
  have isum : Integrable (fun x => E v false x+E v true x) η := (Eint v false).add (Eint v true)
  have iR : Integrable R η := rate.2.1
  refine ⟨(isum.div_const s).add (iR.const_mul 2),fun x =>
    add_nonneg (div_nonneg (add_nonneg (nonneg v false x) (nonneg v true x)) sc.le)
      (mul_nonneg (by norm_num) (rate.2.2.1 x)),?_,fun x => ?_⟩
  · change (∫ x, (E v false x+E v true x)/s+2*R x ∂η)≤4*Δ*ν
    rw [integral_add (isum.div_const s) (iR.const_mul 2),integral_div,integral_add (Eint v false) (Eint v true),integral_const_mul]
    have ep : ((∫ x, E v false x ∂η)+(∫ x, E v true x ∂η))/s≤2*Δ*ν := (div_le_iff₀ sc).mpr
      ((add_le_add (Ecost v false) (Ecost v true)).trans_eq (by ring))
    have rb : (∫ x, R x ∂η)≤Δ*ν := rate.2.2.2.1
    linarith
  · let B := hits D v σ h
    let avg := fun z => ∫ u, B (rt z u) ∂time
    let c := Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length
    let gap := fun z => |c z 1-c z 0|
    have rB : Regular B := Lax641446Proofs.VerticalLaw.hits_regular D P v σ ms h mh
    have joint : Regular (fun p : Lax641446.ForcedPathLaw.Sample D × ℝ => B (rt p.1 p.2)) :=
      rB.comp (Lax641446Proofs.ForcedPathLaw.retime_m D)
    have ra : Regular avg := Lax641446Proofs.PrimaryHistories.regular_average time joint
    have same : (∫ z, avg z ∂μ v x)=∫ z, B z ∂μ v x :=
      (integral_prod _ (joint.integrable ((μ v x).prod time))).symm.trans
        (Lax641446Proofs.PrimaryPresentations.pushed (Lax641446Proofs.ExteriorPaths.retime D P (.inl v) x).2 B rB.1)
    have coarse (u : ℝ) : Regular (fun z => c z u) := by
      have a := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P D.pre.length D.pre.length h mh
      have r : Regular (Lax641446.AdjacentNoise.average (M:=M) H D.pre.length D.pre.length h) :=
        ⟨a.1,1,fun y => (abs_of_nonneg (a.2 y).1).le.trans (a.2 y).2⟩
      exact (r.comp (Lax641446Proofs.ForcedPathLaw.rebuild_m D P (.inl v) σ ms)).comp
        ((Lax641446Proofs.ForcedPathLaw.retime_m D).comp (measurable_id.prodMk measurable_const))
    have gi : Integrable gap (μ v x) := (((coarse 1).sub (coarse 0)).integrable _).abs
    have i0 := (ei v false).integrable (μ v x)
    have i1 := (ei v true).integrable (μ v x)
    have ia := ra.integrable (μ v x)
    have point z : gap z≤e v false z+e v true z+2*s*avg z := by
      have path := Lax641446Proofs.VerticalPath.change D P v σ ms h mh sc.le z
      dsimp only at path
      rw [tm] at path
      change |Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length z 1-
        Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length z 0|≤_
      rw [tm]
      exact path
    have i01 : Integrable (fun z => e v false z+e v true z) (μ v x) := i0.add i1
    have bd := integral_mono gi (i01.add (ia.const_mul (2*s))) point
    simp only [Pi.add_apply] at bd
    rw [integral_add i01 (ia.const_mul (2*s)),integral_add i0 i1,integral_const_mul,same] at bd
    have hit := Lax641446Proofs.VerticalLaw.hit_law d hp P h mh v x
    have HB : (∫ z, B z ∂μ v x)≤2*target M v*V x+R x := hit.le.trans (rate.2.2.2.2 v x)
    have w := Lax641446Proofs.VerticalLaw.width_bound D P v σ ms h mh sc x
    apply w.trans
    calc
      _ ≤ ((E v false x+E v true x)+2*s*(∫ z, B z ∂μ v x))/s := div_le_div_of_nonneg_right bd sc.le
      _ ≤ ((E v false x+E v true x)+2*s*(2*target M v*V x+R x))/s :=
        div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left HB (by positivity : 0≤2*s)) _) sc.le
      _ = _ := by dsimp only [err]; field_simp [sc.ne']; ring
end
end Lax641446Proofs.VerticalPayments
