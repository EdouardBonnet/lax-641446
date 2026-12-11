import Lax641446.ExteriorPaths
import Lax641446Proofs.ExteriorIntegration
import Lax641446Proofs.ForcedPathLaw

namespace Lax641446Proofs.ExteriorPaths
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.ExteriorPaths
open Lax641446.PrimaryHistories Lax641446.PrimaryPresentations Lax641446.ScoreMarginals Lax641446.GradientEnvelope
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

/--
---
conclusion: Lax641446.ExteriorPaths.average
---
Group the slot and fresh data into an independent pair and integrate
them first. This leaves a single bounded observable of the history.
Apply the exterior-history conditional expectation formula. Applying
the same grouping after installing all primary labels identifies its
inner integral with the primary-conditioned path experiment.
-/
theorem average (D : Test H M) (P : Sampler M k) (m : Mode M) (f : Lax641446.ForcedPathLaw.Sample D → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ z, |f z|≤C) :
    let E := fun x => ∫ z, f z ∂pathLaw D P m x
    (∀ x, E x=reveal (raw P.primary) (fixed H.history) (atPrimary D P m f) x) ∧
      Measurable E ∧ (∫ x, E x ∂Measure.pi (raw P.primary))=∫ z, f z ∂Lax641446.ForcedPathLaw.law D P m := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let γ := freshLaw P m
  let A := Fin D.count × Fresh b k
  let aux := D.indexLaw.prod γ
  let F := fun z : History H M × A => f ((z.1,z.2.1),z.2.2)
  let B := fun y : History H M => ∫ a, F (y,a) ∂aux
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pγ : IsProbabilityMeasure γ := by unfold γ freshLaw; infer_instance
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pA : IsProbabilityMeasure aux := inferInstanceAs (IsProbabilityMeasure (D.indexLaw.prod γ))
  have rf : Regular F := (show Regular f from ⟨mf,C,cap⟩).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have rb : Regular B := Lax641446Proofs.PrimaryHistories.regular_average aux rf
  have group (μ : Measure (History H M)) [IsProbabilityMeasure μ] :
      (∫ z, f z ∂(μ.prod D.indexLaw).prod γ)=∫ y, B y ∂μ :=
    (Lax641446Proofs.PrimaryPresentations.pushed (measurePreserving_prodAssoc μ D.indexLaw γ) F rf.1).trans
      (integral_prod F (rf.integrable _))
  have cond := Lax641446Proofs.ExteriorHistories.expectation H P B rb.1 rb.2.choose rb.2.choose_spec
  have each (x) : (∫ z, f z ∂pathLaw D P m x)=∫ y, B y ∂Lax641446.ExteriorHistories.law H P x := by
    have pr := (Lax641446Proofs.ExteriorHistories.history H P x).1
    exact group _
  have primary (z : Labels b k H.history) : atPrimary D P m f z=∫ y, B (rebuild H.history z y) ∂ρ := by
    let restore := rebuild (M:=M) H.history z
    let G := fun p : History H M × A => F (restore p.1,p.2)
    have mr : Measurable restore := (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable.comp
      (measurable_const.prodMk measurable_id)
    have rg : Regular G := rf.comp ((mr.comp measurable_fst).prodMk measurable_snd)
    exact (Lax641446Proofs.PrimaryPresentations.pushed (measurePreserving_prodAssoc ρ D.indexLaw γ) G rg.1).trans
      (integral_prod G (rg.integrable _))
  dsimp only
  simp_rw [each]
  refine ⟨fun x => ?_,cond.2.1,cond.2.2.trans (group ρ).symm⟩
  rw [cond.1 x]
  change reveal (raw P.primary) (fixed H.history) _ x=_
  rw [funext primary]

/--
---
conclusion: Lax641446.ExteriorPaths.retime
---
The exterior history is a probability measure. The slot, fresh programs,
amplitude and time all retain their independent laws. Replacing the
last factor by another independent draw preserves the product measure.
-/
theorem retime (D : Test H M) (P : Sampler M k) (m : Mode M) (x : Labels b k H.history) :
    IsProbabilityMeasure (pathLaw D P m x) ∧
      MeasurePreserving (Function.uncurry (Lax641446.ForcedPathLaw.retime D)) ((pathLaw D P m x).prod time) (pathLaw D P m x) := by
  have pr := (Lax641446Proofs.ExteriorHistories.history H P x).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pf : IsProbabilityMeasure (freshLaw P m) := by unfold freshLaw; infer_instance
  exact ⟨inferInstanceAs (IsProbabilityMeasure (((Lax641446.ExteriorHistories.law H P x).prod D.indexLaw).prod (freshLaw P m))),
    Lax641446Proofs.ForcedPathLaw.retime_law D P m _⟩
end
end Lax641446Proofs.ExteriorPaths
