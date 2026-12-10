import Lax641446.EndpointCosts
import Lax641446Proofs.SignedLookups

namespace Lax641446Proofs.EndpointCosts
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.ForcedPathLaw
open Lax641446.SignedLookups Lax641446.PrimaryHistories Lax641446.FormulaCapture Lax641446.PrimaryPresentations
open Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation
open Lax641446.EndpointCosts Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
set_option maxHeartbeats 750000
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

theorem drop_range (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) :
    Measurable (fun z : (Setting b × Setting b) × (History H M × Fin D.count) => drop D σ h z.1.1 z.1.2 z.2) ∧
      ∀ a b y, 0≤drop D σ h a b y ∧ drop D σ h a b y≤1 := by
  obtain ⟨sm,bd⟩ := Lax641446Proofs.SignedLookups.smoothed_range D P σ ms h mh
  refine ⟨((sm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
    (sm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).max measurable_const,fun a b y => ?_⟩
  exact ⟨le_max_right ..,max_le (by linarith [(bd a y).2,(bd b y).1]) (by norm_num)⟩

theorem expense_range (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) :
    Measurable (fun z : Labels b k H.history × (Setting b × Setting b) => expense D P σ h z.1 z.2.1 z.2.2) ∧
      ∀ x a b, 0≤expense D P σ h x a b ∧ expense D P σ h x a b≤1 := by
  obtain ⟨md,bd⟩ := drop_range D P σ ms h mh
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have r := Lax641446Proofs.ExteriorIntegration.parameter H P D.indexLaw _ md 1
    (fun z => (abs_of_nonneg (bd z.1.1 z.1.2 z.2).1).le.trans (bd ..).2)
  exact ⟨r.1,fun x a b => ⟨integral_nonneg (fun y => (bd a b y).1),(le_abs_self _).trans (r.2 x (a,b))⟩⟩

private def semantic (z : Fresh b k) : Data b := (Lax641446.PrimitivePrograms.pairEval z.1,z.2)

theorem semantic_law (P : Sampler M k) (m : Mode M) :
    MeasurePreserving (fun z : Fresh b k => (Lax641446.PrimitivePrograms.pairEval z.1,z.2)) (freshLaw P m) (dataLaw M m) := by
  have e := Lax641446Proofs.PrimaryPresentations.pmf_map (P.fresh m) Lax641446.PrimitivePrograms.pairEval
  rw [P.fresh_law] at e
  exact e.prod (MeasurePreserving.id _)

/--
---
conclusion: Lax641446.EndpointCosts.mean
---
The bounded endpoint losses can be integrated in either order. Average
the exterior last to restore the ordinary history and independent slot.
Reading the two fresh programs sends their law to the semantic mode law.
Both smoothed extremes then agree with the actual coarse path endpoints.
-/
theorem mean (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (m : Mode M) :
    Measurable (cost D P σ h m) ∧ (∀ x, 0≤cost D P σ h m x ∧ cost D P σ h m x≤1) ∧
    (∫ x, cost D P σ h m x ∂Measure.pi (raw P.primary))=
      ∫ x, max (Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x 0-
        Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x 1) 0 ∂law D P m := by
  let γ := dataLaw M m
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let μ := Lax641446.ExteriorHistories.law H P
  let E := fun (x : Labels b k H.history) v => expense D P σ h x (choose m false v) (choose m true v)
  let F := fun z : (History H M × Fin D.count) × Data b => drop D σ h (choose m false z.2) (choose m true z.2) z.1
  let G := fun z : History H M × (Fin D.count × Data b) => F ((z.1,z.2.1),z.2.2)
  have pγ : IsProbabilityMeasure γ := by unfold γ dataLaw; infer_instance
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pm (x) : IsProbabilityMeasure (μ x) := (Lax641446Proofs.ExteriorHistories.history H P x).1
  have ch := fun side => Lax641446Proofs.SignedLookups.choice_m m side
  obtain ⟨me,be⟩ := expense_range D P σ ms h mh
  obtain ⟨md,bd⟩ := drop_range D P σ ms h mh
  have mE : Measurable (Function.uncurry E) := me.comp (measurable_fst.prodMk (((ch false).comp measurable_snd).prodMk ((ch true).comp measurable_snd)))
  have mF : Measurable F := md.comp ((((ch false).comp measurable_snd).prodMk ((ch true).comp measurable_snd)).prodMk measurable_fst)
  have rf : Regular F := ⟨mF,1,fun z => (abs_of_nonneg (bd _ _ _).1).le.trans (bd _ _ _).2⟩
  have rG : Regular G := rf.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have rE : Regular (Function.uncurry E) := ⟨mE,1,fun z => (abs_of_nonneg (be _ _ _).1).le.trans (be _ _ _).2⟩
  have ca (x) : cost D P σ h m x≤1 := (integral_mono ((rE.comp (measurable_const.prodMk measurable_id)).integrable γ)
    (integrable_const (1:ℝ)) (fun v => (be x (choose m false v) (choose m true v)).2)).trans_eq (by simp)
  refine ⟨(Lax641446Proofs.PrimaryHistories.regular_average γ rE).1,fun x => ⟨integral_nonneg (fun v => (be x _ _).1),ca x⟩,?_⟩
  have regroup (ν : Measure (History H M)) [IsProbabilityMeasure ν] :
      (∫ z, F z ∂(ν.prod D.indexLaw).prod γ)=∫ z, G z ∂ν.prod (D.indexLaw.prod γ) :=
    Lax641446Proofs.PrimaryPresentations.pushed (measurePreserving_prodAssoc ν D.indexLaw γ) G rG.1
  have one (x) : cost D P σ h m x=∫ z, G z ∂(μ x).prod (D.indexLaw.prod γ) :=
    (integral_prod_symm F (rf.integrable ((μ x).prod D.indexLaw |>.prod γ))).symm.trans (regroup (μ x))
  simp_rw [one]
  rw [Lax641446Proofs.ExteriorIntegration.mean H P (D.indexLaw.prod γ) G rG.1 rG.2.choose rG.2.choose_spec,←regroup ρ]
  have push := (MeasurePreserving.id (ρ.prod D.indexLaw)).prod (semantic_law P m)
  rw [←Lax641446Proofs.PrimaryPresentations.pushed push F mF]
  apply integral_congr_ae
  filter_upwards with x
  have eq0 := Lax641446Proofs.SignedLookups.endpoint D m σ h x false
  have eq1 := Lax641446Proofs.SignedLookups.endpoint D m σ h x true
  exact congrArg (fun v => max v 0) (congrArg₂ (·-·) eq0.symm eq1.symm)

/--
---
conclusion: Lax641446.EndpointCosts.paid
---
Apply the oriented path estimate on the actual tested-slot law.
The exterior endpoint-cost identity transports its bound to the
common lookup family for each of the semantic path modes.
-/
theorem paid {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (lowCut : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) (m : Mode (Z.tests F).M) :
    let D := tested (Z.tests F).M d hp
    let P := (Z.tests F).sampler
    (∫ x, cost D P (descriptor d h) h m x ∂Measure.pi (raw P.primary))≤10*(choice Z.plan j).scale*Z.calibration.delta*ν := by
  let D := tested (Z.tests F).M d hp
  let P := (Z.tests F).sampler
  have eq := (mean D P (descriptor d h) (Lax641446Proofs.DeletedOrientation.stable d P h mh).1 h mh m).2.2
  have tm : (pre Z.plan j).length=j.val := d.time
  have path := Lax641446Proofs.ForcedDecrease.decrease Z F h mh ν hn lowCut d good hp m
  refine eq.le.trans ?_
  change (∫ x, max (Lax641446.ForcedDecrease.lookup D m (descriptor d h) h ((pre Z.plan j).length) x 0-
    Lax641446.ForcedDecrease.lookup D m (descriptor d h) h ((pre Z.plan j).length) x 1) 0 ∂law D P m)≤_
  rw [tm]
  exact path

end
end Lax641446Proofs.EndpointCosts
