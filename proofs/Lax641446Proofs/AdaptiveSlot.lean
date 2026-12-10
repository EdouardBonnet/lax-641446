import Lax641446.AdaptiveSlot
import Lax641446Proofs.SharedConditioning

namespace Lax641446Proofs.AdaptiveSlot
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.RedrawnSlot
open Lax641446.ScorePathMenu Lax641446.SharedSlotPath Lax641446.AdaptiveSlot
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

theorem tag_m (D : Test H M) (m : Mode M) : Measurable (fun d : Descriptor D => (some (m,d,true) : Option (Tag M (2^(endSize k 0 D.pre))))) :=
  measurable_of_finite _

theorem draw_m (D : Test H M) (P : Sampler M k) (i : Fin D.count) (m : Mode M)
    (σ : History H M → Descriptor D) (ms : Measurable σ) : Measurable (Function.uncurry (Lax641446.AdaptiveSlot.draw D i m σ)) :=
  (Lax641446Proofs.RedrawnSlot.law D P i).measurable.comp
    (measurable_fst.prodMk (((tag_m D m).comp (ms.comp measurable_fst)).prodMk measurable_snd))

/--
---
conclusion: Lax641446.AdaptiveSlot.expectation
---
With all primary labels fixed, resample the old auxiliary trial. Its
replacement preserves the descriptor. Restrict the new trial to the
matching mode, descriptor and positive sign and integrate its
independent fresh programs, amplitude and time. The mass of the one
matching tag is the same for every value of the descriptor.
-/
theorem expectation (D : Test H M) (P : Sampler M k) (i : Fin D.count) (m : Mode M)
    (σ : History H M → Descriptor D) (ms : Measurable σ) (stable : ∀ y z, σ (redraw D i (y,z))=σ y)
    (f : History H M → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ y, |f y|≤C) (x : Labels b k H.history) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    let β := Lax641446.MarkedTrials.beta M (2^(endSize k 0 D.pre)) D.stage.rate
    (∫ y, matched D i m σ f (Lax641446.PrimaryHistories.rebuild H.history x y) ∂ρ) =
      β * ∫ z, f (Lax641446.AdaptiveSlot.draw D i m σ (Lax641446.PrimaryHistories.rebuild H.history x z.1) z.2) ∂ρ.prod (freshLaw P m) := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let τ := payloadLaw D P
  let R := freshLaw P m
  let β := Lax641446.MarkedTrials.beta M (2^(endSize k 0 D.pre)) D.stage.rate
  let base := Lax641446.PrimaryHistories.rebuild (M:=M) H.history x
  let old := fun z : History H M × Payload D => redraw D i (base z.1,z.2)
  let forced := fun z : History H M × Fresh b k => Lax641446.AdaptiveSlot.draw D i m σ (base z.1) z.2
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pτ : IsProbabilityMeasure τ := Lax641446Proofs.PresentedForcing.trialPr P _ _ _ _
  have pR : IsProbabilityMeasure R := by unfold R freshLaw; infer_instance
  have mb : Measurable base := (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable.comp (measurable_const.prodMk measurable_id)
  have mo : Measurable old := (Lax641446Proofs.RedrawnSlot.law D P i).measurable.comp ((mb.comp measurable_fst).prodMk measurable_snd)
  have mr : Measurable forced := (draw_m D P i m σ ms).comp ((mb.comp measurable_fst).prodMk measurable_snd)
  have event : MeasurableSet {y : History H M | (sample D i y).2.1=some (m,σ y,true)} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (Lax641446Proofs.AmplitudeVariation.sample_m D P i))) ((tag_m D m).comp ms)
  have rt : Regular (matched D i m σ f) := ⟨Measurable.ite event mf measurable_const,|C|,fun y => by
    by_cases eq : (sample D i y).2.1=some (m,σ y,true) <;> simp [matched,eq,(cap y).trans (le_abs_self C)]⟩
  have rf : Regular (fun z => f (forced z)) := ⟨mf.comp mr,C,fun _ => cap _⟩
  dsimp only
  rw [←Lax641446Proofs.RedrawnSlot.conditional D P i x _ rt.1]
  change (∫ z, matched D i m σ f (old z) ∂ρ.prod τ)=β*∫ z, f (forced z) ∂ρ.prod R
  rw [integral_prod _ ((rt.comp mo).integrable _),integral_prod _ (rf.integrable _),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let c : Option (Tag M (2^(endSize k 0 D.pre))) := some (m,σ (base y),true)
  let g := fun z : Fresh b k => f (forced (y,z))
  have point (z : Payload D) : matched D i m σ f (old (y,z))=(if z.1=c then g z.2 else 0) := by
    have e := congrArg Prod.fst (Lax641446Proofs.SharedConditioning.sample_redraw D i (base y,z))
    change (sample D i (old (y,z))).2.1=z.1 at e
    simp only [matched,e,show σ (old (y,z))=σ (base y) from stable _ _]
    rcases z with ⟨tag,v⟩
    by_cases eq : tag=c
    · subst tag; simp only [c,if_true]; rfl
    · simp only [c] at eq
      simp only [c,if_neg eq]
  simp only [point]
  have eq := Lax641446Proofs.MarkedTrials.atTag_bounded P _ _ D.stage.lower D.stage.upper c g
    ((mf.comp mr).comp (measurable_const.prodMk measurable_id)) C (fun _ => cap _)
  have weight := Lax641446Proofs.MarkedTrials.weight_tag M _ _ D.stage.lower D.stage.upper m (σ (base y))
  change (Lax641446.ScorePathMenu.labels M _ _ _ _).weight c=β at weight
  rw [weight] at eq
  exact eq

end
end Lax641446Proofs.AdaptiveSlot
