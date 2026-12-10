import Lax641446.ExteriorHistories
import Lax641446Proofs.SharedLookupKernel
import Lax641446Proofs.GradientEnvelope

namespace Lax641446Proofs.ExteriorHistories
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.PrimaryHistories
open Lax641446.FormulaCapture Lax641446.PrimaryPresentations Lax641446.ForcedProjections Lax641446.ScoreMarginals Lax641446.GradientEnvelope
open Lax641446.ScoreCapture Lax641446.ExteriorCoordinates Lax641446.FiniteWeights Lax641446.SharedStages
open Lax641446.ExteriorHistories Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters}

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

theorem restore_m (H : Plan U k) (P : Sampler M k) (x : Labels b k H.history) : Measurable (restore (M:=M) H x) :=
  (Lax641446Proofs.PrimaryHistories.coupling P H.history).measurable.comp
    (((Lax641446Proofs.ScoreMarginals.measurable_splice (fixed H.history)).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

theorem restore_law (H : Plan U k) (P : Sampler M k) (x : Labels b k H.history) :
    MeasurePreserving (restore H x) ((Measure.pi (raw (h:=halves H.history) P.primary)).prod
      (Lax641446.FrozenScoreExperiment.law P 0 H.history)) (law H P x) := ⟨restore_m H P x,rfl⟩

theorem parts (H : Plan U k) (x : Labels b k H.history) (z : Labels b k H.history × History H M) :
    start 0 H.history (restore H x z).1=frozenScore H.history x ∧
    (restore H x z).2=(Lax641446.PrimaryHistories.rebuild H.history z.1 z.2).2 := by
  let js := H.history
  let S := fixed js
  let pair := fun (a : Labels b k js) (i : Slot (halves js)) => (a (i,false),a (i,true))
  let e := halvesEquiv (halves js)
  have left (i : HalfSlot js) (d : Bool) : (e (.inl i),d) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Lax641446Proofs.SharedStages.frozen_left js i⟩
  have right (i : HalfSlot js) (d : Bool) : (e (.inr i),d)∉S :=
    fun hi => Lax641446Proofs.ExteriorCoordinates.outside_frozen js i (Finset.mem_filter.mp hi).2
  constructor
  · funext w
    have eq := Lax641446Proofs.PrimaryHistories.halfStart (M:=M) (k:=k) 0 js (fun i => pair (splice S x z.1) (e (.inl i))) z.2.1 w
    refine eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
    simp only [pair,splice,if_pos (left i false),if_pos (left i true)]
    rfl
  · apply congrArg (fun p => withPrimary 0 js p z.2.2)
    funext i
    change pair (splice S x z.1) (e (.inr i))=pair z.1 (e (.inr i))
    simp only [pair,splice,if_neg (right i false),if_neg (right i true)]

/--
---
conclusion: Lax641446.ExteriorHistories.history
---
The frozen primary coordinates and the active primary coordinates lie in
disjoint halves. Splicing the exterior therefore keeps the prescribed
frozen score and restores the active world just as an ordinary independent
primary draw does. Projection of that latter coupling has the ordinary
active-world law.
-/
theorem history (H : Plan U k) (P : Sampler M k) (x : Labels b k H.history) :
    IsProbabilityMeasure (law H P x) ∧ MeasurePreserving Prod.snd (law H P x) (worldLaw P 0 H.history) ∧
      ∀ᵐ z ∂law H P x, start 0 H.history z.1=Lax641446.ExteriorCoordinates.frozenScore H.history x := by
  let μ := (Measure.pi (raw (h:=halves H.history) P.primary)).prod (Lax641446.FrozenScoreExperiment.law P 0 H.history)
  let R := restore (M:=M) H x
  have pr := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have pm := Lax641446Proofs.ScoreHistory.probability P 0 H.history
  have mp := restore_law H P x
  have proj : MeasurePreserving (fun a => (Lax641446.PrimaryHistories.rebuild (M:=M) H.history a.1 a.2).2) μ (worldLaw P 0 H.history) :=
    measurePreserving_snd.comp (Lax641446Proofs.PrimaryHistories.coupling P H.history)
  refine ⟨Measure.isProbabilityMeasure_map mp.measurable.aemeasurable,⟨measurable_snd,?_⟩,?_⟩
  · rw [←mp.map_eq,Measure.map_map measurable_snd mp.measurable]
    exact (congrArg (fun f => μ.map f) (funext fun a => (parts H x a).2)).trans proj.map_eq
  · rw [←mp.map_eq,ae_map_iff mp.measurable.aemeasurable]
    · exact Filter.Eventually.of_forall fun a => (parts H x a).1
    · apply measurableSet_eq_fun _ measurable_const
      exact (Lax641446Proofs.ScoreHistory.demand_marginal P 0 H.history).measurable.comp measurable_fst

/--
---
conclusion: Lax641446.ExteriorHistories.expectation
---
Integrating the restored history first over the ordinary trial data and
then over the unexposed primary labels gives the exterior conditional
average. Its measurability and its mean follow from the product-law
conditional expectation identity.
-/
theorem expectation (H : Plan U k) (P : Sampler M k) (f : History H M → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ y, |f y|≤C) :
    (∀ x, (∫ y, f y ∂law H P x)=conditional H P (fixed H.history) f x) ∧
    Measurable (fun x => ∫ y, f y ∂law H P x) ∧
    (∫ x, (∫ y, f y ∂law H P x) ∂Measure.pi (raw P.primary))=∫ y, f y ∂Lax641446.FrozenScoreExperiment.law P 0 H.history := by
  have pr := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have rf : Regular f := ⟨mf,C,cap⟩
  have each (x : Labels b k H.history) : (∫ y, f y ∂law H P x)=conditional H P (fixed H.history) f x := by
    rw [←Lax641446Proofs.PrimaryPresentations.pushed (restore_law H P x) f mf]
    exact integral_prod _ ((rf.comp (restore_m H P x)).integrable _)
  refine ⟨each,?_,?_⟩
  · exact (funext each) ▸ (Lax641446Proofs.GradientEnvelope.conditional_reg H P (fixed H.history) f rf).1
  · simp_rw [each]
    exact Lax641446Proofs.GradientEnvelope.conditional_mean H P (fixed H.history) f rf

end
end Lax641446Proofs.ExteriorHistories
