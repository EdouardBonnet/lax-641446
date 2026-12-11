import Lax641446.ForcedPathLaw
import Lax641446Proofs.AdaptiveEndpoints
import Lax641446Proofs.ForcedMatchCost

namespace Lax641446Proofs.ForcedPathLaw
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.ForcedPathLaw
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

instance prob (D : Test H M) (P : Sampler M k) (m : Mode M) : IsProbabilityMeasure (law D P m) := by
  have h := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  unfold Lax641446.ForcedPathLaw.law Test.indexLaw freshLaw
  infer_instance

theorem rebuild_m (D : Test H M) (P : Sampler M k) (m : Mode M) (σ : History H M → Descriptor D) (ms : Measurable σ) :
    Measurable (rebuild D m σ) := by
  have single i := Lax641446Proofs.AdaptiveSlot.draw_m D P i m σ ms
  let f := fun i : Fin D.count => Function.uncurry (Lax641446.AdaptiveSlot.draw D i m σ)
  have mf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right (fun i => single i)
  exact mf.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

theorem retime_m (D : Test H M) : Measurable (Function.uncurry (retime D)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd))

theorem retime_law (D : Test H M) (P : Sampler M k) (m : Mode M) (ρ : Measure (History H M)) [IsProbabilityMeasure ρ] :
    let μ := (ρ.prod D.indexLaw).prod (freshLaw P m)
    MeasurePreserving (Function.uncurry (retime D)) (μ.prod time) μ := by
  let B := ρ.prod D.indexLaw
  let γ := (Lax641446.PrimaryScoreLaw.pmf (P.fresh m)).toMeasure
  let A := Lax641446.PrimaryScoreLaw.amplitude
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pB : IsProbabilityMeasure B := inferInstanceAs (IsProbabilityMeasure (ρ.prod D.indexLaw))
  have pγ : IsProbabilityMeasure γ := inferInstanceAs (IsProbabilityMeasure (Lax641446.PrimaryScoreLaw.pmf _).toMeasure)
  have pA : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure Lax641446.PrimaryScoreLaw.amplitude)
  have group := ((MeasurePreserving.id B).prod (measurePreserving_prodAssoc γ A time).symm)
  have pack := (measurePreserving_prodAssoc B (γ.prod A) time).symm.comp group
  have put := (measurePreserving_fst (μ:=B.prod (γ.prod A)) (ν:=time)).prod (MeasurePreserving.id time)
  have unpack := ((MeasurePreserving.id B).prod (measurePreserving_prodAssoc γ A time)).comp
    (measurePreserving_prodAssoc B (γ.prod A) time)
  exact unpack.comp (put.comp (pack.prod (MeasurePreserving.id time)))

/--
---
conclusion: Lax641446.ForcedPathLaw.uniform_time
---
Group the history, slot, programs and amplitude before the interpolation
time. The history law is then a product with uniform time. Project away
the old time and pair the fixed coordinates with another independent
uniform time. Restoring the original grouping gives the stated law.
-/
theorem uniform_time (D : Test H M) (P : Sampler M k) (m : Mode M) :
    MeasurePreserving (Function.uncurry (retime D)) ((law D P m).prod time) (law D P m) := by
  have pr := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  exact retime_law D P m _

theorem uniform_slot (D : Test H M) (P : Sampler M k) (m : Mode M) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (f : History H M → ℝ) (rf : Regular f) :
    (∫ x, f (rebuild D m σ x) ∂law D P m)=
      (∑ i : Fin D.count, ∫ z, f (Lax641446.AdaptiveSlot.draw D i m σ z.1 z.2)
        ∂(Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (freshLaw P m))/D.count := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let η := freshLaw P m
  let K := fun i : Fin D.count => fun z : History H M × Fresh b k => f (Lax641446.AdaptiveSlot.draw D i m σ z.1 z.2)
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pη : IsProbabilityMeasure η := by unfold η freshLaw; infer_instance
  have perm := (measurePreserving_prodAssoc D.indexLaw ρ η).comp
    ((Measure.measurePreserving_swap (μ:=ρ) (ν:=D.indexLaw)).prod (MeasurePreserving.id η))
  have mk : Measurable (Function.uncurry K) := measurable_from_prod_countable_right fun i =>
    rf.1.comp (Lax641446Proofs.AdaptiveSlot.draw_m D P i m σ ms)
  have reg : Regular (Function.uncurry K) := ⟨mk,rf.2.choose,fun z => rf.2.choose_spec _⟩
  have eq := Lax641446Proofs.PrimaryPresentations.pushed perm (Function.uncurry K) mk
  change (∫ x, f (rebuild D m σ x) ∂law D P m)=(∑ i, ∫ z, K i z ∂ρ.prod η)/_
  rw [show (∫ x, f (rebuild D m σ x) ∂law D P m)=∫ z, Function.uncurry K z ∂D.indexLaw.prod (ρ.prod η) from eq,
      integral_prod _ (reg.integrable _),Test.indexLaw,Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  simp only [Lax641446.EntropyRounding.mean,Lax641446.FourCalibration.uniform,Fintype.card_fin,Function.uncurry_apply_pair,←Finset.mul_sum]
  ring

/--
---
conclusion: Lax641446.ForcedPathLaw.costs
---
The uniform slot marginal gives the finite average in the forced-defect
estimate. At either fixed time the integral over fresh path data gives
the adaptive endpoint comparison. All three costs refer to the same
ordinary history, selected slot and fresh programs.
-/
theorem costs {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν)
    (hp : 0<(choice Z.plan j).batch) (m : Mode (Z.tests F).M) :
    let D := tested (Z.tests F).M d hp
    let μ := law D (Z.tests F).sampler m
    let y := rebuild D m (descriptor d h)
    (∫ x, Lax641446.MatchedBudget.loss d h (y x) ∂μ)≤4*Z.calibration.delta*ν ∧
    ∀ side : Bool, (∫ x, difference Z.plan j h (y (retime D x (if side then 1 else 0))) ∂μ)
      ≤ (choice Z.plan j).scale * Z.calibration.delta * ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let D := tested (Z.tests F).M d hp
  have ms := (Lax641446Proofs.DeletedOrientation.stable d P h mh).1
  dsimp only
  constructor
  · rw [uniform_slot D P m _ ms _ (Lax641446Proofs.MatchedBudget.loss_regular H P d h mh)]
    exact (Lax641446Proofs.ForcedMatchCost.bound Z F h mh ν hn low d good).choose_spec m
  · intro side
    let y := rebuild D m (descriptor d h)
    let u : ℝ := if side then 1 else 0
    let f := difference (M:=(Z.tests F).M) H j h
    have rc := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j j h mh
    have rl := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j (j+1) h mh
    have rf : Regular f := ⟨continuous_abs.measurable.comp (rc.1.sub rl.1),1,fun x => by
      simp only [f,difference,abs_abs]
      exact abs_sub_le_iff.mpr ⟨by linarith [(rc.2 x).2,(rl.2 x).1],by linarith [(rc.2 x).1,(rl.2 x).2]⟩⟩
    have rr : Regular (fun x => f (y (retime D x u))) :=
      (rf.comp (rebuild_m D P m _ ms)).comp ((retime_m D).comp (measurable_id.prodMk measurable_const))
    have fe := Lax641446Proofs.AdaptiveEndpoints.funded Z F h mh ν low d hp m side
    refine Eq.trans_le ?_ fe
    exact integral_prod _ (rr.integrable (law D P m))

end
end Lax641446Proofs.ForcedPathLaw
