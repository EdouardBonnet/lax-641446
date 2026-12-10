import Lax641446.ForcedDecrease
import Lax641446Proofs.ForcedVelocity
import Lax641446Proofs.ScorePathSlope

namespace Lax641446Proofs.ForcedDecrease
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.ForcedPathLaw
open Lax641446.ForcedVelocity Lax641446.ForcedDecrease Lax641446.TimedSlot
open Lax641446Proofs.ScoreErasureProduct
open scoped Classical Interval
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

theorem unit (d : Frame H j) (h : Score b → Bool) (x : History H M) (c) :
    |orientation d h x c|=1 ∧ orientation d h x c*orientation d h x c=1 := by
  unfold Lax641446.ForcedVelocity.orientation Lax641446.ScoreStageOrientation.direction
  split <;> norm_num

theorem point (d : Frame H j) (hp : 0<(choice H j).batch) (P : Sampler M k)
    (h : Score b → Bool) (mh : Measurable h) (m : Mode M) (sc : 0<(stage H j).scale)
    (x : Lax641446.ForcedPathLaw.Sample (tested M d hp))
    (speed : ∀ c, let D := tested M d hp
      let v := velocity D x.1.2 (rebuild D m (descriptor d h) x) c
      0≤orientation d h x.1.1 c*v ∧ orientation d h x.1.1 c*v≤2) :
    let D := tested M d hp
    let y := fun u => rebuild D m (descriptor d h) (retime D x u)
    let cf := lookup D m (descriptor d h) h j x
    max (cf 0-cf 1) 0 ≤ difference H j h (y 0)+difference H j h (y 1)+
      2*D.stage.scale*(∫ u, Lax641446.MatchedBudget.loss d h (y u) ∂time) := by
  let D := tested M d hp
  let t := D.pre.length+1
  let s := D.stage.scale
  let y := fun u => rebuild D m (descriptor d h) (retime D x u)
  let y₀ := rebuild D m (descriptor d h) x
  let f := lookup D m (descriptor d h) h t x
  let cf := lookup D m (descriptor d h) h j x
  let S := orientation d h x.1.1
  let v := velocity D x.1.2 y₀
  let B := fun c => S c*v c
  let K := fun u c => s*vector (M:=M) H h t (y u) c
  let L := fun u => Lax641446.MatchedBudget.loss d h (y u)
  have ms := (Lax641446Proofs.DeletedOrientation.stable d P h mh).1
  have my : Measurable y := (Lax641446Proofs.ForcedPathLaw.rebuild_m D P m _ ms).comp
    ((Lax641446Proofs.ForcedPathLaw.retime_m D).comp (measurable_const.prodMk measurable_id))
  have rk (c) : Regular (fun u => K u c) := ((Lax641446Proofs.GradientChain.vector_regular H P h mh t c).comp my).scale s
  have rl : Regular L := (Lax641446Proofs.MatchedBudget.loss_regular H P d h mh).comp my
  have deriv_eq (u) : Lax641446.ScorePathSlope.derivative S B K u=s*∑ c, v c*vector (M:=M) H h t (y u) c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have us : S c*S c=1 := (unit d h x.1.1 c).2
    change (S c*v c)*(S c*(s*_))=s*(v c*_)
    linear_combination v c*(s*vector (M:=M) H h t (y u) c)*us
  have loss_eq (u) : Lax641446.ScorePathSlope.defect S K u=s*L u := by
    let z := retime D x u
    have stable : d.deleted (M:=M) h (y u)=d.deleted (M:=M) h x.1.1 :=
      ((Lax641446Proofs.DeletedOrientation.stable d P h mh).2 x.1.2 x.1.1 (some (m,descriptor d h x.1.1,true),z.2)).1
    change _=s*Lax641446.MatchedBudget.loss d h (y u)
    rw [←Lax641446Proofs.MatchedBudget.local_cost d h (y u) D.pre.length d.time,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    change |s*vector (M:=M) H h t (y u) c|-S c*(s*vector (M:=M) H h t (y u) c)=_
    have pos : 0<s := sc
    rw [abs_mul,abs_of_pos pos,stable]
    change s*|vector (M:=M) H h t (y u) c|-S c*(s*vector (M:=M) H h t (y u) c)=s*(|vector (M:=M) H h t (y u) c|-S c*vector (M:=M) H h t (y u) c)
    ring
  have path (u : ℝ) : HasDerivAt f (Lax641446.ScorePathSlope.derivative S B K u) u := by
    rw [deriv_eq]
    have deriv := Lax641446Proofs.TimedSlot.derivative D x.1.2 y₀ h mh u
    have at' (a) : Lax641446.TimedSlot.curve D x.1.2 y₀ a=y a := Lax641446Proofs.ForcedVelocity.curve D m (descriptor d h) x a
    simp only [at'] at deriv
    exact deriv
  have rd : Regular (Lax641446.ScorePathSlope.derivative S B K) :=
    Lax641446Proofs.ScoreMarginals.reg_sum Finset.univ _ (fun c _ => ((rk c).scale (S c)).scale (B c))
  have si : IntervalIntegrable (Lax641446.ScorePathSlope.derivative S B K) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (rd.integrable time)
  have li : IntervalIntegrable (Lax641446.ScorePathSlope.defect S K) volume 0 1 := by
    rw [show Lax641446.ScorePathSlope.defect S K=fun u => s*L u from funext loss_eq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((rl.scale s).integrable time)
  have est := Lax641446Proofs.ScorePathSlope.decrease f (cf 0) (cf 1) S B K (fun c => (unit d h x.1.1 c).1.le)
    speed (fun u _ => path u) si li
  rw [intervalIntegral.integral_of_le zero_le_one,show Lax641446.ScorePathSlope.defect S K=fun u => s*L u from funext loss_eq,integral_const_mul] at est
  have tm : D.pre.length=j.val := d.time
  have diff (a : ℝ) : |cf a-f a|=difference H j h (y a) := by
    change |Lax641446.AdjacentNoise.average H D.pre.length j h (y a)-Lax641446.AdjacentNoise.average H D.pre.length (D.pre.length+1) h (y a)|=_
    rw [tm]
    rfl
  rw [diff,diff] at est
  change max (cf 0-cf 1) 0≤difference H j h (y 0)+difference H j h (y 1)+2*s*(∫ u, L u ∂time)
  rw [mul_assoc]
  exact est

/--
---
conclusion: Lax641446.ForcedDecrease.decrease
---
Integrate the path derivative against uniform time. Its oriented
speed is at most 2, and the orientation at each parent remains the
one used in the funded fine defect. The two endpoint changes each
cost one stage error. The time-averaged fine defect costs at most
4 stage errors and occurs with coefficient 2.
-/
theorem decrease {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) (m : Mode (Z.tests F).M) :
    let D := tested (Z.tests F).M d hp
    let coarse := lookup D m (descriptor d h) h j
    (∫ x, max (coarse x 0-coarse x 1) 0 ∂law D (Z.tests F).sampler m)≤10*(choice Z.plan j).scale*Z.calibration.delta*ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let D := tested (Z.tests F).M d hp
  let μ := law D P m
  let s := D.stage.scale
  let Δ := (Z.calibration.delta:ℝ)
  let y := rebuild D m (descriptor d h)
  let c := lookup D m (descriptor d h) h j
  let E := fun u x => difference H j h (y (retime D x u))
  let L := fun x => Lax641446.MatchedBudget.loss d h (y x)
  let avg := fun x => ∫ u, L (retime D x u) ∂time
  have pr : IsProbabilityMeasure μ := Lax641446Proofs.ForcedPathLaw.prob D P m
  have seq : H.choices.reverse=before H j++choice H j::afterStage H j := by
    simp only [before,choice,afterStage,List.getElem_cons_drop,List.take_append_drop]
  have sc : 0<s := by
    change (0:ℝ)<((choice H j).scale:ℝ)
    exact_mod_cast (Lax641446Proofs.FundedHistory.at_stage H _ _ _ seq).scale_pos
  have ms := (Lax641446Proofs.DeletedOrientation.stable d P h mh).1
  have my := Lax641446Proofs.ForcedPathLaw.rebuild_m D P m _ ms
  have mr (a : ℝ) : Measurable (fun x => y (retime D x a)) := my.comp ((Lax641446Proofs.ForcedPathLaw.retime_m D).comp (measurable_id.prodMk measurable_const))
  have nc := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j j h mh
  have nf := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j (j+1) h mh
  have re (u) : Regular (E u) := ⟨(continuous_abs.measurable.comp (nc.1.sub nf.1)).comp (mr u),1,fun x => by
    simp only [E,difference,abs_abs]
    exact abs_sub_le_iff.mpr ⟨by linarith [(nc.2 (y (retime D x u))).2,(nf.2 (y (retime D x u))).1],
      by linarith [(nc.2 (y (retime D x u))).1,(nf.2 (y (retime D x u))).2]⟩⟩
  have tm : D.pre.length=j.val := d.time
  have rc (u) : Regular (fun x => c x u) := by
    have := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P D.pre.length j h mh
    exact ⟨this.1.comp (mr u),1,fun x => (abs_of_nonneg (this.2 _).1).le.trans (this.2 _).2⟩
  have cd := (rc 0).sub (rc 1)
  have down : Integrable (fun x => max (c x 0-c x 1) 0) μ := by
    apply Integrable.of_bound (cd.1.max measurable_const).aestronglyMeasurable (|cd.2.choose|)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
    exact max_le ((le_abs_self _).trans ((cd.2.choose_spec x).trans (le_abs_self _))) (abs_nonneg _)
  have rl : Regular L := (Lax641446Proofs.MatchedBudget.loss_regular H P d h mh).comp my
  have joint : Regular (fun z : Lax641446.ForcedPathLaw.Sample D × ℝ => L (retime D z.1 z.2)) := rl.comp (Lax641446Proofs.ForcedPathLaw.retime_m D)
  have ra : Regular avg := Lax641446Proofs.PrimaryHistories.regular_average time joint
  have eq : (∫ x, avg x ∂μ)=∫ x, L x ∂μ := (integral_prod _ (joint.integrable (μ.prod time))).symm.trans
    (Lax641446Proofs.PrimaryPresentations.pushed (Lax641446Proofs.ForcedPathLaw.uniform_time D P m) L rl.1)
  have pt : ∀ᵐ x ∂μ, max (c x 0-c x 1) 0≤E 0 x+E 1 x+2*s*avg x := by
    filter_upwards [Lax641446Proofs.ForcedVelocity.speed d hp P h m] with x vel
    exact point d hp P h mh m sc x vel
  have i0 := (re 0).integrable μ
  have i1 := (re 1).integrable μ
  have iA := ra.integrable μ
  have integ := integral_mono_ae down ((i0.add i1).add (iA.const_mul (2*s))) pt
  simp only [Pi.add_apply] at integ
  have i01 : Integrable (fun x => E 0 x+E 1 x) μ := i0.add i1
  rw [integral_add i01 (iA.const_mul (2*s)),integral_add i0 i1,integral_const_mul,eq] at integ
  obtain ⟨defect,ep⟩ := Lax641446Proofs.ForcedPathLaw.costs Z F h mh ν hn low d good hp m
  have left : (∫ x, E 0 x ∂μ)≤ s*Δ*ν := ep false
  have right : (∫ x, E 1 x ∂μ)≤ s*Δ*ν := ep true
  have last : (∫ x, L x ∂μ)≤4*Δ*ν := defect
  exact integ.trans ((add_le_add (add_le_add left right) (mul_le_mul_of_nonneg_left last (by positivity : 0≤2*s))).trans_eq (by change _=10*s*Δ*ν; ring))

end
end Lax641446Proofs.ForcedDecrease
