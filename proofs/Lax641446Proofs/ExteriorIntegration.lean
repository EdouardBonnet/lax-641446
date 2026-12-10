import Lax641446.ExteriorIntegration
import Lax641446Proofs.ExteriorHistories

namespace Lax641446Proofs.ExteriorIntegration
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.PrimaryHistories Lax641446.PrimaryPresentations
open Lax641446.ForcedProjections Lax641446.FormulaCapture Lax641446.ExteriorHistories Lax641446.ExteriorIntegration
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {A T : Type} [MeasurableSpace A] [MeasurableSpace T]

/--
---
conclusion: Lax641446.ExteriorIntegration.parameter
---
Represent each exterior measure by the same independent primary-label
and history draws, with the exterior spliced back into those labels.
The resulting integrand is jointly measurable in the two parameters
and all random coordinates. Averaging over a probability law preserves
its absolute bound.
-/
theorem parameter (H : Plan U k) (P : Sampler M k) (η : Measure A) [IsProbabilityMeasure η] (f : T × History H M × A → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ z, |f z|≤C) :
    Measurable (Function.uncurry (average H P η f)) ∧ ∀ x t, |average H P η f x t|≤C := by
  let μ := Measure.pi (raw (h:=halves H.history) P.primary)
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let Ω := (Labels b k H.history × History H M) × A
  let base := (μ.prod ρ).prod η
  let G := fun z : (Labels b k H.history × T) × Ω => f (z.1.2,restore H z.1.1 z.2.1,z.2.2)
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi (raw (h:=halves H.history) P.primary)))
  have pr : IsProbabilityMeasure base := inferInstanceAs (IsProbabilityMeasure ((μ.prod ρ).prod η))
  have r : Measurable (Function.uncurry (restore (M:=M) H)) :=
    (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable.comp
      (((Lax641446Proofs.ScoreMarginals.measurable_splice (Lax641446.GradientEnvelope.fixed H.history)).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  have mg : Measurable G := mf.comp ((measurable_snd.comp measurable_fst).prodMk
    ((r.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))
  let g := fun z : Labels b k H.history × T => ∫ w, G (z,w) ∂base
  have rg := Lax641446Proofs.PrimaryHistories.regular_average base (show Regular G from ⟨mg,C,fun z => cap _⟩)
  have eq (z : Labels b k H.history × T) : g z=average H P η f z.1 z.2 :=
    Lax641446Proofs.PrimaryPresentations.pushed ((Lax641446Proofs.ExteriorHistories.restore_law H P z.1).prod (MeasurePreserving.id η))
      (fun v => f (z.2,v)) (mf.comp (measurable_const.prodMk measurable_id))
  constructor
  · change Measurable (fun z : Labels b k H.history × T => average H P η f z.1 z.2)
    rw [←funext eq]; exact rg.1
  · intro x t
    rw [←eq (x,t)]
    apply (abs_integral_le_integral_abs (μ:=base)).trans
    exact (integral_mono ((show Regular (fun w => G ((x,t),w)) from
      ⟨mg.comp (measurable_const.prodMk measurable_id),C,fun _ => cap _⟩).integrable base).abs (integrable_const C) (fun _ => cap _)).trans_eq (by simp)

/--
---
conclusion: Lax641446.ExteriorIntegration.mean
---
First integrate over the independent additional variables, obtaining a
bounded measurable function of the history. Its conditional exterior
mean is its ordinary mean. Product integration on each side gives the
claimed joint expectation.
-/
theorem mean (H : Plan U k) (P : Sampler M k) (η : Measure A) [IsProbabilityMeasure η] (f : History H M × A → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ z, |f z|≤C) :
    (∫ x, (∫ y, f y ∂(Lax641446.ExteriorHistories.law H P x).prod η) ∂Measure.pi (raw P.primary))=
      ∫ y, f y ∂(Lax641446.FrozenScoreExperiment.law P 0 H.history).prod η := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let F := fun z : History H M => ∫ a, f (z,a) ∂η
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have rf : Regular f := ⟨mf,C,cap⟩
  have rF : Regular F := Lax641446Proofs.PrimaryHistories.regular_average η rf
  have one (x) : (∫ y, f y ∂(Lax641446.ExteriorHistories.law H P x).prod η)=∫ z, F z ∂Lax641446.ExteriorHistories.law H P x := by
    have pr := (Lax641446Proofs.ExteriorHistories.history H P x).1
    exact integral_prod _ (rf.integrable _)
  simp_rw [one]
  rw [integral_prod f (rf.integrable (ρ.prod η))]
  exact (Lax641446Proofs.ExteriorHistories.expectation H P F rF.1 rF.2.choose rF.2.choose_spec).2.2
end
end Lax641446Proofs.ExteriorIntegration
