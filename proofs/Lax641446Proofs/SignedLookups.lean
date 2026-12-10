import Lax641446.SignedLookups
import Lax641446Proofs.SignedBackground
import Lax641446Proofs.ExteriorIntegration

namespace Lax641446Proofs.SignedLookups
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.ForcedPathLaw
open Lax641446.HistoryNoise Lax641446.FiniteWeights Lax641446.PrimaryHistories Lax641446.SignedBackground
open Lax641446.SignedLookups Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

theorem read_m (s : ℝ) (h : Score b → Bool) (mh : Measurable h) : Measurable (Function.uncurry (read s h)) := by
  let f := fun q : Option Bool × ℝ × Bool => factor q.1 q.2.1 q.2.2
  have mf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro o
    rcases o with _|e
    · exact measurable_fst
    · cases e
      · exact ((measurable_of_finite sign).comp measurable_snd).neg
      · exact (measurable_of_finite sign).comp measurable_snd
  apply (measurable_of_finite indicator).comp
  apply mh.comp
  apply measurable_pi_lambda
  intro w
  have sgn : Measurable (fun z : Setting b × State b => factor z.1.1.1 z.1.2 (z.2.2 w)) :=
    mf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply w).comp (measurable_snd.comp measurable_snd))))
  have hit : Measurable (fun z : Setting b × State b => indicator (z.1.1.2 w)) :=
    (measurable_of_finite indicator).comp ((measurable_pi_apply w).comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  exact ((measurable_pi_apply w).comp (measurable_fst.comp measurable_snd)).add ((measurable_const.mul sgn).mul hit)

theorem choice_m (m : Mode M) (side : Bool) : Measurable (choose m side) := by
  have hi : Measurable (high (b:=b)) := measurable_of_finite _
  have lo : Measurable (low (b:=b)) := measurable_of_finite _
  have am : Measurable (fun z : Data b => atAmp z.1.1 z.2.1) := (measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)
  rcases m with y|⟨⟨i,d⟩|e⟩
  · cases side <;> first | exact lo.comp (measurable_fst.comp measurable_fst) | exact hi.comp (measurable_fst.comp measurable_fst)
  · cases d <;> cases side <;> first
      | exact hi.comp (measurable_fst.comp measurable_fst)
      | exact hi.comp (measurable_snd.comp measurable_fst)
      | exact lo.comp (measurable_fst.comp measurable_fst)
      | exact lo.comp (measurable_snd.comp measurable_fst)
  · cases e <;> cases side <;> first | exact am | exact lo.comp (measurable_fst.comp measurable_fst) | exact hi.comp (measurable_fst.comp measurable_fst)

theorem smoothed_range (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h) :
    Measurable (Function.uncurry (smoothed D σ h)) ∧ ∀ e z, 0≤smoothed D σ h e z ∧ smoothed D σ h e z≤1 := by
  let τ := noiseLaw k 0 H.history H.radius
  let G := fun z : (Setting b × (History H M × Fin D.count)) × Noise k 0 H.history => read D.stage.scale h z.1.1 (state D σ z.1.2.2 z.1.2.1 z.2)
  have pr : IsProbabilityMeasure τ := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius
    (fun t => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 t).1)).1
  have mg : Measurable G := (read_m D.stage.scale h mh).comp ((measurable_fst.comp measurable_fst).prodMk
    ((Lax641446Proofs.SignedBackground.state_m D P σ ms).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have pos (z) : 0≤G z := Lax641446Proofs.FiniteWeights.indicator_nonneg _
  have cap (z) : G z≤1 := Lax641446Proofs.FiniteWeights.indicator_le_one _
  have rg : Regular G := ⟨mg,1,fun z => (abs_of_nonneg (pos z)).le.trans (cap z)⟩
  refine ⟨(Lax641446Proofs.PrimaryHistories.regular_average τ rg).1, fun e z => ⟨integral_nonneg (fun n => pos ((e,z),n)),?_⟩⟩
  exact (integral_mono ((rg.comp (measurable_const.prodMk measurable_id)).integrable τ) (integrable_const (1:ℝ)) (fun n => cap ((e,z),n))).trans_eq (by simp)

/--
---
conclusion: Lax641446.SignedLookups.measurable
---
Each endpoint is a measurable evaluation of the score, predicate and sign.
The lookup is Boolean before the preceding noise is integrated, giving
the unit-interval bound. Integrating the difference between the upper
and lower smoothed lookups over the exterior law gives a measurable
width for each predicate.
-/
theorem measurable (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h) :
    Measurable (Function.uncurry (smoothed D σ h)) ∧ (∀ e z, 0≤smoothed D σ h e z ∧ smoothed D σ h e z≤1) ∧
      Measurable (Function.uncurry (width D P σ h)) := by
  obtain ⟨sm,bd⟩ := smoothed_range D P σ ms h mh
  let F := fun z : Predicate b × (History H M × Fin D.count) => smoothed D σ h (high z.1) z.2-smoothed D σ h (low z.1) z.2
  have mf : Measurable F := (sm.comp (((measurable_of_finite high).comp measurable_fst).prodMk measurable_snd)).sub
    (sm.comp (((measurable_of_finite low).comp measurable_fst).prodMk measurable_snd))
  have cap z : |F z|≤1 := abs_sub_le_iff.mpr ⟨by linarith [(bd (high z.1) z.2).2,(bd (low z.1) z.2).1],
    by linarith [(bd (high z.1) z.2).1,(bd (low z.1) z.2).2]⟩
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  exact ⟨sm,bd,(Lax641446Proofs.ExteriorIntegration.parameter H P D.indexLaw F mf 1 cap).1.div_const _⟩

private theorem menu (s : ℝ) (h : Score b → Bool) (m : Mode M) (side : Bool) (v : State b) (e : Data b) :
    Lax641446.SignedBackground.value s h m side v e=read s h (choose m side e) v := by
  apply congrArg (fun S => indicator (h S))
  funext w
  rcases m with y|⟨⟨t,d⟩|d⟩
  · cases side <;> simp [choose,high,low,endpoints,factor] <;> ring
  · cases d <;> cases side <;> simp [choose,high,low,endpoints,factor] <;> ring
  · cases d <;> cases side <;> simp [choose,high,low,atAmp,endpoints,factor] <;> ring

/--
---
conclusion: Lax641446.SignedLookups.endpoint
---
Choose the lower, upper or ordinary amplitude specified by the endpoint
of the mode. Inserting this choice into the common background gives the
same lookup on each preceding noise realization. Average this identity
over that noise before comparing the two endpoints.
-/
theorem endpoint (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (h : Score b → Bool)
    (x : Lax641446.ForcedPathLaw.Sample D) (side : Bool) :
    Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x (if side then 1 else 0)=
      smoothed D σ h (choose m side (Lax641446.PrimitivePrograms.pairEval x.2.1,x.2.2)) x.1 := by
  rw [Lax641446Proofs.SignedBackground.endpoint]
  apply integral_congr_ae
  filter_upwards with r
  exact menu ..

/--
---
conclusion: Lax641446.SignedLookups.amplitude
---
An ordinary amplitude lookup ignores the reference sign. Integrate first
over the preceding noise and then over the exterior history and slot.
Projection of this joint background to its score has precisely the
omitted-slot kernel in the definition of the coarse amplitude value.
-/
theorem amplitude (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (x : Labels b k H.history) (r : Predicate b) (a : ℝ) :
    (∫ y, smoothed D σ h (atAmp r a) y ∂(Lax641446.ExteriorHistories.law H P x).prod D.indexLaw)=
      Lax641446.SharedLookupKernel.value D P h x r a := by
  let μ := Lax641446.ExteriorHistories.law H P x
  let τ := noiseLaw k 0 H.history H.radius
  let κ := Lax641446.SignedBackground.kernel D P σ x
  let s := D.stage.scale
  let f := fun y : Score b => indicator (h (Lax641446.DeletedBackgrounds.translate s a r y))
  let B := fun z : (History H M × Fin D.count) × Noise k 0 H.history => state D σ z.1.2 z.1.1 z.2
  have pμ : IsProbabilityMeasure μ := (Lax641446Proofs.ExteriorHistories.history H P x).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pτ : IsProbabilityMeasure τ := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius
    (fun t => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 t).1)).1
  have mt : Measurable (Lax641446.DeletedBackgrounds.translate s a r) := measurable_pi_lambda _ fun w => (measurable_pi_apply w).add measurable_const
  have mf : Measurable f := (measurable_of_finite indicator).comp (mh.comp mt)
  have mp : MeasurePreserving B ((μ.prod D.indexLaw).prod τ) κ := (Lax641446Proofs.SignedBackground.state_m D P σ ms).measurePreserving _
  have pj := (Lax641446Proofs.SignedBackground.marginal D P σ ms x).2
  let F := fun z => f (B z).1
  have rf : Regular F := (show Regular f from ⟨mf,1,fun y => (abs_of_nonneg (Lax641446Proofs.FiniteWeights.indicator_nonneg _)).le.trans (Lax641446Proofs.FiniteWeights.indicator_le_one _)⟩).comp (pj.comp mp).measurable
  change (∫ z, (∫ n, F (z,n) ∂τ) ∂μ.prod D.indexLaw)=_
  exact (integral_prod F (rf.integrable _)).symm.trans (Lax641446Proofs.PrimaryPresentations.pushed (pj.comp mp) f mf)

end
end Lax641446Proofs.SignedLookups
