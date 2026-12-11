import Lax641446.WidthPayments
import Lax641446Proofs.CommonWidthLoss
import Lax641446Proofs.PredicateSignal

namespace Lax641446Proofs.WidthPayments
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.PrimaryHistories Lax641446.SignedLookups Lax641446.EndpointCosts
open Lax641446.WidthThreshold Lax641446.EntropyRounding Lax641446.CommonWidthLoss Lax641446.GradientChain Lax641446.FormulaComparisons
open Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.SharedLookupKernel Lax641446.PrimaryPresentations
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem width_regular (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h) (r : Predicate b) :
    Regular (fun x => width D P σ h x r) := by
  obtain ⟨_,bd,mw⟩ := Lax641446Proofs.SignedLookups.measurable D P σ ms h mh
  refine ⟨mw.comp (measurable_id.prodMk measurable_const),1/|D.stage.scale|,fun x => ?_⟩
  have p := (Lax641446Proofs.ExteriorHistories.history H P x).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  unfold width
  rw [abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  let μ := (Lax641446.ExteriorHistories.law H P x).prod D.indexLaw
  let V := fun y => smoothed D σ h (high r) y-smoothed D σ h (low r) y
  have pr : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.ExteriorHistories.law H P x).prod D.indexLaw))
  have re : Regular V := (Lax641446Proofs.CommonWidthLoss.at_setting D P σ ms h mh (high r)).sub
    (Lax641446Proofs.CommonWidthLoss.at_setting D P σ ms h mh (low r))
  have cap (y) : |V y|≤1 := abs_sub_le_iff.mpr ⟨by linarith [(bd (high r) y).2,(bd (low r) y).1],
    by linarith [(bd (high r) y).1,(bd (low r) y).2]⟩
  exact (abs_integral_le_integral_abs (f:=V) (μ:=μ)).trans
    ((integral_mono (re.integrable μ).abs (integrable_const (1:ℝ)) cap).trans_eq (by simp))

private theorem positive_part {A : Type} [MeasurableSpace A] {f : A → ℝ} (hf : Regular f) :
    Regular (fun x => max (f x) 0) := by
  refine ⟨hf.1.max measurable_const,|hf.2.choose|,fun x => ?_⟩
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le ((le_abs_self _).trans ((hf.2.choose_spec x).trans (le_abs_self _))) (abs_nonneg _)

private theorem pair_payment {A : Type} [MeasurableSpace A] (η : Measure A) (f g L : A → ℝ)
    (fi : Integrable f η) (gi : Integrable g η) (li : Integrable L η) (s K a : ℝ) (hs : 0<s) (ha : 0≤a)
    (paidF : (∫ z, f z ∂η)≤s*K) (paidG : (∫ z, g z ∂η)≤s*K)
    (bound : ∀ z, L z≤a*(f z+g z)/s) : (∫ z, L z ∂η)≤a*(2*K) := by
  have fg : Integrable (fun z => f z+g z) η := fi.add gi
  have p := integral_mono li ((fg.const_mul a).div_const s) bound
  rw [integral_div,integral_const_mul,integral_add fi gi] at p
  refine p.trans ((div_le_iff₀ hs).mpr ?_)
  calc
    _ ≤ a*(s*K+s*K) := mul_le_mul_of_nonneg_left (add_le_add paidF paidG) ha
    _ = _ := by ring

/--
---
conclusion: Lax641446.WidthPayments.bounds
---
The finite predicate and pair laws preserve measurability and boundedness.
Integrate the two pointwise width inequalities over the exterior, add
the payments of their two modes, and divide by the positive stage scale.
The amplitude inequality carries a further factor of 2.
-/
theorem bounds {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (lowCut : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) :
    let D := tested (Z.tests F).M d hp
    let P := (Z.tests F).sampler
    let η := Measure.pi (raw (h:=Lax641446.FormulaCapture.halves Z.plan.history) P.primary)
    let w := width D P (descriptor d h) h
    let g := response D P h
    let L := amplitudeLoss D P (descriptor d h) h
    (∀ z r, Integrable (fun a => max (|g z r a|-w z r) 0) Lax641446.PrimaryScoreLaw.amplitude) ∧
      Integrable L η ∧ (∫ z, L z ∂η)≤40*Z.calibration.delta*ν ∧
      ∀ o, Integrable (fun z => downward (ordered (Z.tests F).M o) (w z)) η ∧
        (∫ z, downward (ordered (Z.tests F).M o) (w z) ∂η)≤20*Z.calibration.delta*ν := by
  let H := Z.plan
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let D := tested M d hp
  let η := Measure.pi (raw (h:=Lax641446.FormulaCapture.halves H.history) P.primary)
  let σ := descriptor (M:=M) d h
  let w := width D P σ h
  let g := response D P h
  let s := (D.stage.scale:ℝ)
  let K := 10*(Z.calibration.delta:ℝ)*ν
  let c := cost D P σ h
  have seq : H.choices.reverse=before H j++choice H j::afterStage H j := by
    simp only [before,choice,afterStage,List.getElem_cons_drop,List.take_append_drop]
  have sc : 0<s := by
    change (0:ℝ)<((choice H j).scale:ℝ)
    exact_mod_cast (Lax641446Proofs.FundedHistory.at_stage H _ _ _ seq).scale_pos
  have ms := (Lax641446Proofs.DeletedOrientation.stable d P h mh).1
  have pη : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (raw (h:=Lax641446.FormulaCapture.halves H.history) P.primary)))
  have wi (r) : Regular (fun x => w x r) := width_regular D P σ ms h mh r
  have dl (r) : Regular (fun z : Labels _ _ H.history × ℝ => max (|g z.1 r z.2|-w z.1 r) 0) := by
    have gr := Lax641446Proofs.PredicateSignal.response_regular D P h mh r
    have ab : Regular (fun z : Labels _ _ H.history × ℝ => |g z.1 r z.2|) :=
      ⟨continuous_abs.measurable.comp gr.1,gr.2.choose,fun z => (abs_abs _).le.trans (gr.2.choose_spec z)⟩
    exact positive_part (ab.sub ((wi r).comp measurable_fst))
  have ci (e) : Integrable (c e) η := by
    obtain ⟨m,range,_⟩ := Lax641446Proofs.EndpointCosts.mean D P σ ms h mh e
    exact (show Regular (c e) from ⟨m,1,fun z => (abs_of_nonneg (range z).1).le.trans (range z).2⟩).integrable _
  have paid (e) : (∫ z, c e z ∂η)≤s*K :=
    (Lax641446Proofs.EndpointCosts.paid Z F h mh ν hn lowCut d good hp e).trans_eq (by
      change 10*((choice H j).scale:ℝ)*Z.calibration.delta*ν=((choice H j).scale:ℝ)*(10*Z.calibration.delta*ν)
      ring)
  let Q := vertical M none
  have li : Integrable (amplitudeLoss D P σ h) η :=
    (Lax641446Proofs.ScoreMarginals.reg_sum Finset.univ _ (fun r _ =>
      (Lax641446Proofs.PrimaryHistories.regular_average Lax641446.PrimaryScoreLaw.amplitude (dl r)).scale (Q.weight r))).integrable _
  refine ⟨fun z r => ((dl r).comp (measurable_const.prodMk measurable_id)).integrable _,li,?_,fun o => ?_⟩
  · have est := pair_payment η _ _ _ (ci (.inr (.inr true))) (ci (.inr (.inr false))) li s K 2 sc (by norm_num)
      (paid _) (paid _) (Lax641446Proofs.CommonWidthLoss.amplitude D P σ ms h mh sc)
    exact est.trans_eq (by dsimp [K]; ring)
  · let Q' := Lax641446.WidthThreshold.ordered M o
    have oi : Integrable (fun z => downward Q' (w z)) η :=
      (Lax641446Proofs.ScoreMarginals.reg_sum Finset.univ _ (fun p _ =>
        (positive_part ((wi p.1).sub (wi p.2))).scale (Q'.weight p))).integrable _
    refine ⟨oi,?_⟩
    have est := pair_payment η _ _ _ (ci (.inr (.inl (o,true)))) (ci (.inr (.inl (o,false)))) oi s K 1 sc (by norm_num)
      (paid _) (paid _) (fun z => by simpa only [one_mul] using Lax641446Proofs.CommonWidthLoss.ordered D P σ ms h mh sc z o)
    exact est.trans_eq (by dsimp [K]; ring)
end
end Lax641446Proofs.WidthPayments
