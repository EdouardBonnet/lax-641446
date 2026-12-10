import Lax641446.StageFirstMoment
import Lax641446Proofs.EmpiricalGradients
import Lax641446Proofs.ClippedMoments

namespace Lax641446Proofs.StageFirstMoment
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedStages Lax641446.FineAmplitude
open Lax641446.FormulaComparisons Lax641446.GradientChain Lax641446.GradientEnvelope Lax641446.PrimaryPresentations
open Lax641446.ScoreAmplitudeBounds Lax641446.ScoreCapture Lax641446.FormulaCapture Lax641446.ScoreStageOrientation
open Lax641446.SharedSlotPath Lax641446.FiniteWeights Lax641446.EmpiricalGradients
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {q : ℕ} {hq : 0<q} {mix : ℝ}

private instance primaryPr {b k : ℕ} {M : Tests b} (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) :
    IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨u,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

private theorem norm_at (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν)
    (t : ℕ) (fit : t≤Z.calibration.stages) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    (∫ x, normOne (vector (M:=(Z.tests F).M) H h t x) ∂ρ)≤(Lax641446.FormulaSchedule.T q+1)*ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let S := background (exterior H.history)
  let η := Measure.pi (raw (h:=halves H.history) P.primary)
  let K := vector (M:=(Z.tests F).M) H h t
  let N := fun x => normOne (K x)
  have reg : Regular N := Lax641446Proofs.GradientEnvelope.norm_regular K (Lax641446Proofs.GradientChain.vector_regular H P h mh t)
  let idx : Fin (Z.calibration.stages+1) := ⟨t,Nat.lt_succ_of_le fit⟩
  have le (x) : conditional H P S N x≤upper H P h x := Finset.le_sup'
    (fun i : Fin (Z.calibration.stages+1) => conditional H P S (fun y => normOne (vector H h i.val y)) x) (Finset.mem_univ idx)
  obtain ⟨_,_,iu,_,_,_,hu⟩ := Lax641446Proofs.GradientEnvelope.means Z F h mh ν low
  exact (Lax641446Proofs.GradientEnvelope.conditional_mean H P S N reg).symm.le.trans
    ((integral_mono ((Lax641446Proofs.GradientEnvelope.conditional_reg H P S N reg).integrable η) iu le).trans hu)

/--
---
conclusion: Lax641446.StageFirstMoment.mass
---
Use the actual labelled slots at the selected stage. Their empirical
marked cells pull back to the marked events in the funded comparison.
The raw gradient cost on these cells is at most the marked budget times
the variance, and that budget is at most the hit probability. Bound the
remaining cells by the mean of the conditional gradient envelope.
-/
theorem mass (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool)
    (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν) (D : Family Z.plan (Z.tests F).M)
    (j : Fin Z.calibration.stages) :
    let t := D.test j
    let p := Z.calibration.common.hit
    let ρ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 Z.plan.history
    (∑ i, ∫ x, weighted t i h x ∂ρ)≤t.count*(2*p*((Lax641446.FormulaSchedule.T q+1)*ν)+p*ν) := by
  let H := Z.plan
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let U := Z.calibration.funding hq
  let pre := Lax641446.GradientChain.pre H j
  let s := Lax641446.GradientChain.stage H j
  let post := Lax641446.GradientChain.post H j
  let S := choice H j
  let J := 2^(endSize Z.calibration.common.queries 0 pre)
  let n := S.batch
  let r := S.slots/2-S.batch
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  obtain ⟨eq,pos,shape⟩ := D.actual j
  obtain ⟨_,cnt,cap⟩ := low.stage j none
  let t : Test H M := ⟨pre,s,post,eq,s.count,pos,id,none⟩
  have named : D.test j=t := shape
  have time : pre.length=j.val := by simpa only [named] using D.level j
  let E := event t n r cnt
  let marked := Lax641446.HistoryMarks.active (M:=M) H pre s post eq n r cnt
  let V := Lax641446.HistoryVariation.variation H P pre.length marked h
  have mark := Lax641446Proofs.GradientChain.marked H P h mh pre.length E
  change (∑ u, ∫ x in E u, |vector (M:=M) H h (pre.length+1) x u| ∂ρ) ≤ V at mark
  have raw : U.T/U.marked J S*V≤U.T*ν := cap
  have split : H.choices.reverse=before H j++S::afterStage H j := by
    simp only [S,before,afterStage,choice,List.getElem_cons_drop,List.take_append_drop]
  have paid := Lax641446Proofs.FundedHistory.at_stage H _ _ _ split
  have rate : (0:ℝ)<S.replacement := by exact_mod_cast paid.rate_pos
  have families : 0<U.families J := by unfold Parameters.families; exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr U.modes_pos)) (pow_pos (by norm_num) _)
  have funded : 0<U.marked J S := lt_min U.p_pos (mul_pos U.delta_pos (div_pos rate families))
  have vcap : V≤U.p*ν := by
    rw [div_mul_eq_mul_div,div_le_iff₀ funded] at raw
    have le : U.T*V≤U.T*(U.marked J S*ν) := raw.trans_eq (by ring)
    exact (le_of_mul_le_mul_left le U.T_pos).trans (mul_le_mul_of_nonneg_right (min_le_left ..) hn)
  have fine := norm_at Z F h mh ν low (pre.length+1) (by rw [time]; exact j.isLt)
  have empirical := Lax641446Proofs.EmpiricalGradients.sum t P n r cnt h mh
  dsimp only
  rw [named]
  refine empirical.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have same : M.p=Z.calibration.common.hit := (Z.tests F).hit_eq
  rw [same]
  exact add_le_add (mul_le_mul_of_nonneg_left fine (mul_nonneg (by norm_num) Z.calibration.common.hit_pos.le)) (mark.trans vcap)

private theorem absolute {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} (t : Test H M) (i : Fin t.count)
    (h : Score b → Bool) (x : History H M) :
    weighted t i h x≤normOne (vector (M:=M) H h (t.pre.length+1) x) := by
  unfold weighted Lax641446.SharedConditioning.tagged
  split
  · apply Finset.sum_le_sum
    intro u _
    cases hit t i x u <;> simp [indicator]
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/--
---
conclusion: Lax641446.StageFirstMoment.response
---
The shared probability is at least one half. Cancel the absolute
stage scale in the conditional amplitude bound. Bounding its positive
cells by all cells gives the envelope estimate. Integrating the same
bound without dropping its shared hits, and summing over slots, gives
the first-moment estimate.
-/
theorem response (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool)
    (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν) (D : Family Z.plan (Z.tests F).M)
    (j : Fin Z.calibration.stages) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let t := D.test j
    let p := Z.calibration.common.hit
    let η := Measure.pi (raw (h:=Lax641446.FormulaCapture.halves H.history) P.primary)
    let b := fun i x => D.response P h true ⟨j,i⟩ x/t.stage.scale
    (∀ i x, |x (D.slot ⟨j,i⟩,true)|≤1 → |b i x|≤8*upper H P h x) ∧
      (∑ i, ∫ x, |b i x| ∂η)≤t.count*Lax641446.FormulaSchedule.moment q*p*ν := by
  let H := Z.plan
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let t := D.test j
  let p := Z.calibration.common.hit
  let T := Lax641446.FormulaSchedule.T q
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let S := background (exterior H.history)
  let K := vector (M:=M) H h (t.pre.length+1)
  let N := fun x => normOne (K x)
  let G := fun i => conditional H P S (weighted t i h)
  let b := fun i x => D.response P h true ⟨j,i⟩ x/t.stage.scale
  have reg i := Lax641446Proofs.FineAmplitude.weighted_regular t P i h mh
  have RG i := Lax641446Proofs.GradientEnvelope.conditional_reg H P S _ (reg i)
  have rn : Regular N := Lax641446Proofs.GradientEnvelope.norm_regular K (Lax641446Proofs.GradientChain.vector_regular H P h mh _)
  have bound (i) (x) (supp : |x (D.slot ⟨j,i⟩,true)|≤1) : |b i x|≤8*G i x := by
    let a := D.response P h true ⟨j,i⟩ x
    have fair : 1/2≤1-t.stage.rate := by linarith only [(D.rate j).1]
    have cap : (1-t.stage.rate) * |a|≤4 * |t.stage.scale| * G i x :=
      Lax641446Proofs.FineAmplitude.component t P (D.shared j) i h mh _ _ supp
    have pos : 0≤G i x := integral_nonneg fun _ => integral_nonneg fun _ => Lax641446Proofs.FineAmplitude.weighted_nonneg ..
    change |a/t.stage.scale|≤_
    rw [abs_div]
    by_cases zero : t.stage.scale=0
    · simp [zero,pos]
    · rw [div_le_iff₀ (abs_pos.mpr zero)]
      have le := (mul_le_mul_of_nonneg_right fair (abs_nonneg a)).trans cap
      linarith only [show (1/2:ℝ) * |a| ≤ 4*(G i x * |t.stage.scale|) from le.trans_eq (by ring)]
  have size : t.pre.length+1≤Z.calibration.stages := by change (D.test j).pre.length+1≤_; rw [D.level j]; exact j.isLt
  let idx : Fin (Z.calibration.stages+1) := ⟨t.pre.length+1,Nat.lt_succ_of_le size⟩
  have cap (i x) : G i x≤upper H P h x :=
    (Lax641446Proofs.GradientEnvelope.mono_conditional H P S _ N (reg i) rn (absolute t i h) x).trans (Finset.le_sup'
      (fun u : Fin (Z.calibration.stages+1) => conditional H P S (fun y => normOne (vector H h u.val y)) x) (Finset.mem_univ idx))
  refine ⟨fun i x supp => (bound i x supp).trans (mul_le_mul_of_nonneg_left (cap i x) (by norm_num)),?_⟩
  have per (i) : (∫ x, |b i x| ∂η)≤8*∫ y, weighted t i h y ∂ρ := by
    let c := (D.slot ⟨j,i⟩,true)
    have supp : ∀ᵐ x ∂η, |x c|≤1 := (measurePreserving_eval μ c).quasiMeasurePreserving.ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support
    have rb := (Lax641446Proofs.SharedStages.response_regular D P h mh true ⟨j,i⟩).integrable η
    have bb : Integrable (b i) η := rb.div_const t.stage.scale
    have le := integral_mono_ae bb.abs (((RG i).scale 8).integrable η) (supp.mono fun x hx => bound i x hx)
    rw [integral_const_mul,Lax641446Proofs.GradientEnvelope.conditional_mean H P S _ (reg i)] at le
    exact le
  have both := Finset.sum_le_sum (s:=Finset.univ) fun i _ => per i
  rw [←Finset.mul_sum] at both
  have supply := mul_le_mul_of_nonneg_left (mass Z F h mh ν hn low D j) (by norm_num : (0:ℝ)≤8)
  refine (both.trans supply).trans ?_
  have price : 0≤T := (Z.calibration.funding hq).T_pos.le
  have diff : 0≤(t.count:ℝ)*p*ν*(16*T+40) := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Z.calibration.common.hit_pos.le) hn) (by linarith)
  change 8*(t.count*(2*p*((T+1)*ν)+p*ν))≤t.count*(32*(T+2))*p*ν
  linarith only [diff]

end
end Lax641446Proofs.StageFirstMoment
