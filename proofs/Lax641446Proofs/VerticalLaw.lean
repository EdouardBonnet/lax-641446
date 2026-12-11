import Lax641446.VerticalLaw
import Lax641446Proofs.ExteriorPaths
import Lax641446Proofs.VerticalPath
import Lax641446Proofs.CommonWidthLoss
import Lax641446Proofs.VerticalBudget

namespace Lax641446Proofs.VerticalLaw
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu Lax641446.AdaptiveSlot
open Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.WidthThreshold Lax641446.SignedLookups
open Lax641446.PrimaryHistories Lax641446.PrimaryPresentations Lax641446.EntropyRounding Lax641446.ExteriorPaths
open Lax641446.ScoreMarginals Lax641446.GradientEnvelope Lax641446.MatchedBudget Lax641446.VerticalLaw
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

theorem hits_regular (D : Test H M) (P : Sampler M k) (v : Vertical M) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) : Regular (hits D v σ h) := by
  let K := fun i => Lax641446.VerticalMatch.mass D i h
  have rk i : Regular (K i) := Lax641446Proofs.VerticalMatch.mass_regular D P i h mh
  have rK : Regular (Function.uncurry K) := ⟨measurable_from_prod_countable_right fun i => (rk i).1,
    ∑ i, |(rk i).2.choose|,fun z => ((rk z.1).2.choose_spec z.2).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg ((rk i).2.choose)) (Finset.mem_univ z.1)))⟩
  exact rK.comp (g:=fun z : Lax641446.ForcedPathLaw.Sample D => (z.1.2,Lax641446.ForcedPathLaw.rebuild D (.inl v) σ z))
    ((measurable_snd.comp measurable_fst).prodMk (Lax641446Proofs.ForcedPathLaw.rebuild_m D P (.inl v) σ ms))

/--
---
conclusion: Lax641446.VerticalLaw.width_bound
---
Push the fresh draw to its evaluated first predicate. Its law is the
vertical law because the predicate pair is drawn on the diagonal.
For each predicate, apply the absolute-value inequality to the integral
over its independent background. Fubini and the two endpoint identities
identify the resulting expectation with the coarse path change.
-/
theorem width_bound (D : Test H M) (P : Sampler M k) (v : Vertical M) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (sc : 0<D.stage.scale) (x : Labels b k H.history) :
    let f := Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length
    mean (vertical M v) (fun r => |width D P σ h x r|)≤(∫ z, |f z 1-f z 0| ∂pathLaw D P (.inl v) x)/D.stage.scale := by
  let Q := vertical M v
  let m : Mode M := .inl v
  let ρ := (Lax641446.ExteriorHistories.law H P x).prod D.indexLaw
  let μ := (Lax641446.PrimaryScoreLaw.pmf Q).toMeasure
  let pairμ := (Lax641446.PrimaryScoreLaw.pmf (Lax641446.PrefixLaws.mapLaw Q (fun r => (r,r)))).toMeasure
  let r := fun z : Fresh b k => z.1.1.eval
  let f := Lax641446.ForcedDecrease.lookup D m σ h D.pre.length
  let V := smoothed D σ h
  let A := fun z : (History H M × Fin D.count) × Predicate b => |V (high z.2) z.1-V (low z.2) z.1|
  have px := (Lax641446Proofs.ExteriorHistories.history H P x).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.ExteriorHistories.law H P x).prod D.indexLaw))
  have pμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Lax641446.PrimaryScoreLaw.pmf _).toMeasure)
  have dup := Lax641446Proofs.PrimaryPresentations.pmf_map Q (fun p => (p,p))
  have forget : MeasurePreserving Prod.fst pairμ μ := by
    refine ⟨measurable_fst,?_⟩
    rw [show pairμ=μ.map (fun r => (r,r)) from dup.map_eq.symm,Measure.map_map measurable_fst dup.measurable]
    exact Measure.map_id
  have sem := Lax641446Proofs.EndpointCosts.semantic_law P m
  have push : MeasurePreserving r (freshLaw P m) μ :=
    forget.comp ((measurePreserving_fst (μ:=pairμ) (ν:=Lax641446.PrimaryScoreLaw.amplitude.prod time)).comp sem)
  obtain ⟨sm,bd⟩ := Lax641446Proofs.SignedLookups.smoothed_range D P σ ms h mh
  have eval (e : Predicate b → Setting b) (me : Measurable e) : Measurable (fun z : (History H M × Fin D.count) × Predicate b => V (e z.2) z.1) :=
    sm.comp ((me.comp measurable_snd).prodMk measurable_fst)
  have rA : Regular A := ⟨continuous_abs.measurable.comp ((eval high (measurable_of_finite _)).sub (eval low (measurable_of_finite _))),1,fun z => by
    rw [show |A z|=|V (high z.2) z.1-V (low z.2) z.1| from abs_abs _]
    exact abs_sub_le_iff.mpr ⟨by linarith [(bd (high z.2) z.1).2,(bd (low z.2) z.1).1],
      by linarith [(bd (high z.2) z.1).1,(bd (low z.2) z.1).2]⟩⟩
  have localBound (p) : |width D P σ h x p|≤(∫ y, A (y,p) ∂ρ)/D.stage.scale := by
    rw [width,abs_div,abs_of_pos sc]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs sc.le
  have est := Lax641446Proofs.PrefixLaws.mean_mono Q localBound
  rw [Lax641446Proofs.PrefixLaws.mean_div] at est
  apply est.trans_eq
  apply congrArg (·/D.stage.scale)
  rw [←Lax641446Proofs.PrimaryScoreLaw.pmf_average,←integral_prod_symm A (rA.integrable (ρ.prod μ))]
  have eq := Lax641446Proofs.PrimaryPresentations.pushed ((MeasurePreserving.id ρ).prod push) A rA.1
  refine eq.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  have left := Lax641446Proofs.SignedLookups.endpoint D m σ h z false
  have right := Lax641446Proofs.SignedLookups.endpoint D m σ h z true
  exact congrArg abs (congrArg₂ (·-·) right.symm left.symm)

/--
---
conclusion: Lax641446.VerticalLaw.hit_law
---
After fixing the primary labels, integrate the fresh path data and
ordinary history for each tested slot. Their uniform average is the
forced hit-gradient observable in the full stage because the two
embeddings of a tested slot have the same index. Revealing the
exterior gives the asserted conditional identity.
-/
theorem hit_law (d : Frame H j) (hp : 0<(choice H j).batch) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (v : Vertical M) (x : Labels b k H.history) :
    let D := tested M d hp
    let t := full M d hp
    let σ := descriptor (M:=M) d h
    (∫ z, hits D v σ h z ∂pathLaw D P (.inl v) x)=
      reveal (raw P.primary) (fixed H.history) (Lax641446.VerticalMatch.forced t P (split M d hp) v σ h) x := by
  let D := tested M d hp
  let t := full M d hp
  let m : Mode M := .inl v
  let σ := descriptor (M:=M) d h
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let γ := freshLaw P m
  let f := hits D v σ h
  have ms := (Lax641446Proofs.DeletedOrientation.stable d P h mh).1
  have rf : Regular f := hits_regular D P v σ ms h mh
  have pρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pγ : IsProbabilityMeasure γ := by unfold γ freshLaw; infer_instance
  have ext := (Lax641446Proofs.ExteriorPaths.average D P m f rf.1 rf.2.choose rf.2.choose_spec).1 x
  apply ext.trans
  apply congrArg (fun F => reveal (raw P.primary) (fixed H.history) F x)
  funext z
  let restore := rebuild (M:=M) H.history z
  let G := fun a : Fin D.count × History H M × Fresh b k => f ((restore a.2.1,a.1),a.2.2)
  have mr : Measurable restore := (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable.comp
    (measurable_const.prodMk measurable_id)
  have rg : Regular G := rf.comp (((mr.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).prodMk
    (measurable_snd.comp measurable_snd))
  have perm := (measurePreserving_prodAssoc D.indexLaw ρ γ).comp
    ((Measure.measurePreserving_swap (μ:=ρ) (ν:=D.indexLaw)).prod (MeasurePreserving.id γ))
  have eq := (Lax641446Proofs.PrimaryPresentations.pushed perm G rg.1).trans (integral_prod G (rg.integrable _))
  change atPrimary D P m f z=_
  rw [show atPrimary D P m f z=(∫ i, ∫ y, G (i,y) ∂ρ.prod γ ∂D.indexLaw) from eq,
    Test.indexLaw,Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  simp only [Lax641446.EntropyRounding.mean,Lax641446.FourCalibration.uniform,Fintype.card_fin,←Finset.mul_sum]
  change 1/(D.count:ℝ)*(∑ i, ∫ y, G (i,y) ∂ρ.prod γ)=(∑ i : Fin D.count, _)/(D.count:ℝ)
  rw [one_div,inv_mul_eq_div]
  apply congrArg (·/(D.count:ℝ))
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with y
  rfl
end
end Lax641446Proofs.VerticalLaw
