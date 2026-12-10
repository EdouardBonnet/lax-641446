import Lax641446.MatchedBudget
import Lax641446Proofs.MatchedGradients
import Lax641446Proofs.DeletedOrientation
import Lax641446Proofs.SelectedStage
import Lax641446Proofs.AdaptiveSlot

namespace Lax641446Proofs.MatchedBudget
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.MatchedGradients Lax641446.DeletedOrientation Lax641446.MarkedTrials Lax641446.MatchedBudget
open Lax641446.ScoreStageOrientation Lax641446.FiniteWeights Lax641446.SharedSlotPath Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

theorem marked_integral (t : Test H M) (P : Sampler M k) {n r : ℕ} (cnt : n+r=t.count)
    (h : Score b → Bool) (mh : Measurable h) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    Integrable (markedMass t cnt h) ρ ∧ (∫ x, markedMass t cnt h x ∂ρ) =
      ∑ u, ∫ x in Lax641446.EmpiricalGradients.event t n r cnt u, |vector (M:=M) H h (t.pre.length+1) x u| ∂ρ := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let E := Lax641446.EmpiricalGradients.event t n r cnt
  let K := vector (M:=M) H h (t.pre.length+1)
  have pr : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have me u := Lax641446Proofs.EmpiricalGradients.event_m t P n r cnt u
  have mi u : Integrable ((E u).indicator (fun x => |K x u|)) ρ :=
    ((Lax641446Proofs.GradientChain.vector_regular H P h mh _ u).integrable ρ).abs.indicator (me u)
  refine ⟨integrable_finsetSum Finset.univ (fun u _ => mi u),?_⟩
  unfold markedMass
  rw [integral_finsetSum _ (fun u _ => mi u)]
  exact Finset.sum_congr rfl fun u _ => integral_indicator (me u)

/--
---
conclusion: Lax641446.MatchedBudget.payment
---
Use the marked comparison of the actual stage. Its funded weight is the
smaller of the honest hit rate and the stage tolerance times the
replacement match probability. The integral of the marked gradient in
the full history is bounded by this comparison. The schedule guarantees
positive batch size and match probability.
-/
theorem payment {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j) :
    ∃ hp : 0<(choice Z.plan j).batch,
      let M := (Z.tests F).M
      let t := full M d hp
      let β := beta M (2^(endSize Z.calibration.common.queries 0 t.pre)) t.stage.rate
      let ρ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 Z.plan.history
      0<β ∧ Integrable (markedMass t (split M d hp) h) ρ ∧
        (∫ x, markedMass t (split M d hp) h x ∂ρ) ≤ β*Z.calibration.delta*ν := by
  let H := Z.plan
  let U := Z.calibration.funding hq
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let S := choice H j
  let J := 2^(endSize Z.calibration.common.queries 0 (pre H j))
  have seq : H.choices.reverse=before H j++S::afterStage H j := by
    simp only [S,before,afterStage,choice,List.getElem_cons_drop,List.take_append_drop]
  have paid := Lax641446Proofs.FundedHistory.at_stage H _ _ _ seq
  let hp : 0<S.batch := paid.batch_pos
  let t := full M d hp
  let cnt := Lax641446.MatchedBudget.split M d hp
  let n := S.batch
  let r := rest H j
  let E := Lax641446.EmpiricalGradients.event t n r cnt
  let V := Lax641446.HistoryVariation.variation H P (pre H j).length (Lax641446.HistoryMarks.active H (pre H j) (stage H j) (post H j) d.split n r cnt) h
  have mark := Lax641446Proofs.GradientChain.marked H P h mh (pre H j).length E
  change (∑ u, ∫ x in E u, |vector (M:=M) H h ((pre H j).length+1) x u| ∂Lax641446.FrozenScoreExperiment.law P 0 H.history) ≤ V at mark
  obtain ⟨_,_,cost⟩ := low.stage j none
  have raw : U.T/U.marked J S*V≤U.T*ν := cost
  have rate : 0<(S.replacement:ℝ) := by exact_mod_cast paid.rate_pos
  have rate1 : (S.replacement:ℝ)≤1 := paid.rate_half.trans (by norm_num)
  have rt : t.stage.rate=(S.replacement:ℝ) := max_eq_right (le_min zero_le_one rate.le) |>.trans (min_eq_right rate1)
  have den : 0<U.families J := by unfold Parameters.families; exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr U.modes_pos)) (pow_pos (by norm_num) _)
  have mpos : 0<U.matchRate J S := div_pos rate den
  have mb : U.matchRate J S=beta M J t.stage.rate := by
    unfold Parameters.matchRate Parameters.families beta
    rw [rt,show modes M=U.modes from (Z.tests F).modes_eq]
  have funding : 0<U.marked J S := lt_min U.p_pos (mul_pos U.delta_pos mpos)
  have bounded : V≤U.marked J S*ν := by
    rw [div_mul_eq_mul_div,div_le_iff₀ funding] at raw
    exact le_of_mul_le_mul_left (raw.trans_eq (show U.T*ν*U.marked J S=U.T*(U.marked J S*ν) by ring)) U.T_pos
  have toBeta : V≤beta M J t.stage.rate*Z.calibration.delta*ν := by
    calc
      _ ≤ U.marked J S*ν := bounded
      _ ≤ (U.Δ*U.matchRate J S)*ν := mul_le_mul_of_nonneg_right (min_le_right ..) hn
      _ = _ := by rw [mb]; change U.Δ*_ *ν=_*U.Δ*ν; ring
  have mi := marked_integral t P cnt h mh
  exact ⟨hp,mb ▸ mpos,mi.1,mi.2.le.trans (mark.trans toBeta)⟩

theorem loss_regular (H : Plan U k) (P : Sampler M k) (d : Frame H j)
    (h : Score b → Bool) (mh : Measurable h) : Regular (loss d h (M:=M)) :=
  Lax641446Proofs.GradientChain.defect_regular d.parent _ _ (Lax641446Proofs.GradientChain.vector_regular H P h mh _)
    (fun u => (Lax641446Proofs.GradientChain.deleted_regular H P h mh j d u).1)

private theorem ratio_regular (d : Frame H j) (hp : 0<(choice H j).batch) (P : Sampler M k)
    (h : Score b → Bool) (mh : Measurable h) (m : Mode M)
    (pos : 0<beta M (2^(endSize k 0 (pre H j))) (stage H j).rate) : Regular (ratio d hp h m) := by
  let t := full M d hp
  let cnt := Lax641446.MatchedBudget.split M d hp
  let n := (choice H j).batch
  let r := rest H j
  let β := beta M (2^(endSize k 0 (pre H j))) (stage H j).rate
  let frac := fun x => frequency t cnt x (tagMatch m (descriptor d h x))
  have ms := (Lax641446Proofs.DeletedOrientation.stable d P h mh).1
  have bit (i : Fin n) : Measurable (fun x => indicator (tagMatch m (descriptor d h x) (sample t ((i.castAdd r).cast cnt) x))) := by
    let tag := fun x : History H M => (sample t ((i.castAdd r).cast cnt) x).2.1
    have mt : Measurable tag := measurable_fst.comp (measurable_snd.comp (Lax641446Proofs.AmplitudeVariation.sample_m t P _))
    have me := measurableSet_eq_fun mt ((Lax641446Proofs.AdaptiveSlot.tag_m t m).comp ms)
    have eq : (fun x : History H M => indicator (tagMatch m (descriptor d h x) (sample t ((i.castAdd r).cast cnt) x))) =
        fun x => if tag x=some (m,descriptor d h x,true) then (1:ℝ) else 0 := by
      funext x
      simp only [tagMatch,indicator,decide_eq_true_eq,tag]
      by_cases e : (sample t ((i.castAdd r).cast cnt) x).2.1=some (m,descriptor d h x,true) <;> simp [e] <;> first | rfl | exact e
    rw [eq]; exact Measurable.ite me measurable_const measurable_const
  have mf : Measurable frac := (Finset.measurable_fun_sum Finset.univ (fun i _ => bit i)).div_const _
  refine ⟨mf.div_const β,1/β,fun x => ?_⟩
  have range := Lax641446Proofs.MatchedGradients.range t cnt hp x (tagMatch m (descriptor d h x))
  change |frac x / β|≤1/β
  rw [abs_of_nonneg (div_nonneg range.1 pos.le)]
  exact div_le_div_of_nonneg_right range.2 pos.le

private theorem local_cost (d : Frame H j) (h : Score b → Bool) (x : History H M) (a : ℕ) (e : a=j.val) :
    (∑ u : Fin (count k H.history (a+1)), (|vector (M:=M) H h (a+1) x u|-
      direction (d.deleted (M:=M) h x (d.parent (u.cast (congrArg (fun s => count k H.history (s+1)) e))))*vector (M:=M) H h (a+1) x u))=loss d h x := by
  subst a
  rfl

/--
---
conclusion: Lax641446.MatchedBudget.orientation
---
Apply the empirical defect inequality with the actual deleted-gradient
descriptor at each sampled history. Its first term costs at most twice
the good-stage defect. For its second term the marked-gradient payment
contains the exact match probability, which cancels the inverse
matching weight. Together these terms cost at most 4 stage errors.
-/
theorem orientation {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν) :
    ∃ hp : 0<(choice Z.plan j).batch, ∀ m : Mode (Z.tests F).M,
      let ρ := Lax641446.FrozenScoreExperiment.law (Z.tests F).sampler 0 Z.plan.history
      Integrable (fun x => loss d h x * ratio d hp h m x) ρ ∧
        (∫ x, loss d h x * ratio d hp h m x ∂ρ) ≤ 4*Z.calibration.delta*ν := by
  let H := Z.plan
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let Δ := Z.calibration.delta
  obtain ⟨hp,pos,mi,bound⟩ := payment Z F h mh ν hn low d
  let t := full M d hp
  let cnt := Lax641446.MatchedBudget.split M d hp
  let β := beta M (2^(endSize Z.calibration.common.queries 0 (pre H j))) (stage H j).rate
  have pr : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have ei := (loss_regular H P d h mh).integrable ρ
  refine ⟨hp,fun m => ?_⟩
  have rat := ratio_regular d hp P h mh m pos
  have total : Integrable (fun x => loss d h x * ratio d hp h m x) ρ :=
    ei.mul_bdd rat.1.aestronglyMeasurable (Filter.Eventually.of_forall rat.2.choose_spec)
  refine ⟨total,?_⟩
  have point (x : History H M) : loss d h x*ratio d hp h m x ≤ 2*loss d h x+(2/β)*markedMass t cnt h x := by
    let sgn := fun u : Fin (count _ H.history ((pre H j).length+1)) =>
      direction (d.deleted (M:=M) h x (d.parent (u.cast (congrArg (fun a => count _ H.history (a+1)) d.time))))
    have s_bd u : |sgn u|≤1 := by unfold sgn direction; split <;> norm_num
    have e := Lax641446Proofs.MatchedGradients.defect t cnt hp h mh x m (descriptor d h x) sgn s_bd pos
    have c := local_cost d h x (pre H j).length d.time
    dsimp only at e
    change _*(frequency t cnt x (tagMatch m (descriptor d h x))/β)≤2*_+2/β*markedMass t cnt h x at e
    rw [show (∑ u, (|vector (M:=M) H h (t.pre.length+1) x u|-sgn u*vector (M:=M) H h (t.pre.length+1) x u))=loss d h x from c] at e
    exact e
  have raw := integral_mono total ((ei.const_mul 2).add (mi.const_mul (2/β))) point
  simp only [Pi.add_apply] at raw
  rw [integral_add (ei.const_mul 2) (mi.const_mul (2/β)),integral_const_mul,integral_const_mul] at raw
  have gb : (∫ x, loss d h x ∂ρ)≤Δ*ν := good
  have fine := add_le_add (mul_le_mul_of_nonneg_left gb (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left bound (div_nonneg (by norm_num : (0:ℝ)≤2) pos.le))
  refine raw.trans (fine.trans_eq ?_)
  change 2*(Δ*ν)+(2/β)*(β*Δ*ν)=4*Δ*ν
  have nz : β ≠ 0 := ne_of_gt pos
  field_simp [nz]
  ring

end
end Lax641446Proofs.MatchedBudget
