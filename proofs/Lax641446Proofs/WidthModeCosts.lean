import Lax641446.WidthModeCosts
import Lax641446Proofs.EndpointCosts

namespace Lax641446Proofs.WidthModeCosts
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.PrimaryHistories Lax641446.SignedLookups Lax641446.EndpointCosts
open Lax641446.WidthThreshold Lax641446.EntropyRounding Lax641446.PrimaryScoreLaw Lax641446.PrefixLaws Lax641446Proofs.ScoreErasureProduct
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

/--
---
conclusion: Lax641446.WidthModeCosts.ordered
---
Both ordered modes draw the given ordered predicate pair. Their fixed
endpoints ignore amplitude and time. Integrating these independent
coordinates leaves the finite average over the pair law, in forward
order for upper endpoints and reverse order for lower endpoints.
-/
theorem ordered (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (h : Score b → Bool) (x : Labels b k H.history) (j : Ordered M) :
    cost D P σ h (.inr (.inl (j,true))) x=mean (Lax641446.WidthThreshold.ordered M j) (fun p => expense D P σ h x (high p.1) (high p.2)) ∧
    cost D P σ h (.inr (.inl (j,false))) x=mean (Lax641446.WidthThreshold.ordered M j) (fun p => expense D P σ h x (low p.2) (low p.1)) := by
  let Q := Lax641446.WidthThreshold.ordered M j
  have pair (f : Predicate b × Predicate b → ℝ) :
      (∫ z : Data b, f z.1 ∂(pmf Q).toMeasure.prod (Lax641446.PrimaryScoreLaw.amplitude.prod time))=mean Q f := by
    rw [integral_fun_fst f,Lax641446Proofs.PrimaryScoreLaw.pmf_average]
    simp
  exact ⟨pair (fun p => expense D P σ h x (high p.1) (high p.2)),pair (fun p => expense D P σ h x (low p.2) (low p.1))⟩

private theorem amplitude_mean (Q : Law (Predicate b)) (f : Predicate b → ℝ → ℝ) (rf : Regular (Function.uncurry f)) :
    (∫ z : Data b, f z.1.1 z.2.1 ∂(pmf (mapLaw Q (fun r => (r,r)))).toMeasure.prod (Lax641446.PrimaryScoreLaw.amplitude.prod time))=
      mean Q (fun r => ∫ a, f r a ∂Lax641446.PrimaryScoreLaw.amplitude) := by
  let μ := (pmf Q).toMeasure
  let η := (pmf (mapLaw Q (fun r => (r,r)))).toMeasure
  let γ := Lax641446.PrimaryScoreLaw.amplitude
  have dup := Lax641446Proofs.PrimaryPresentations.pmf_map Q (fun r => (r,r))
  have forget : MeasurePreserving Prod.fst η μ := by
    refine ⟨measurable_fst,?_⟩
    rw [show η=μ.map (fun r => (r,r)) from dup.map_eq.symm,Measure.map_map measurable_fst dup.measurable]
    exact Measure.map_id
  have pμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (pmf Q).toMeasure)
  have pγ : IsProbabilityMeasure γ := inferInstanceAs (IsProbabilityMeasure Lax641446.PrimaryScoreLaw.amplitude)
  have mp := forget.prod (measurePreserving_fst (μ:=γ) (ν:=time))
  refine (Lax641446Proofs.PrimaryPresentations.pushed mp (Function.uncurry f) rf.1).trans ?_
  rw [integral_prod _ (rf.integrable (μ.prod γ)),Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  rfl

/--
---
conclusion: Lax641446.WidthModeCosts.amplitude
---
The two endpoints of the sampled predicate pair are the same conjunction.
Reading its first coordinate recovers the conjunction law, independently
of the fresh amplitude. At one mode the comparison starts at the lower
endpoint, and at the other it ends at the upper endpoint.
-/
theorem amplitude (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (x : Labels b k H.history) :
    cost D P σ h (.inr (.inr true)) x=mean (vertical M none) (fun r => ∫ a, expense D P σ h x (low r) (atAmp r a) ∂Lax641446.PrimaryScoreLaw.amplitude) ∧
    cost D P σ h (.inr (.inr false)) x=mean (vertical M none) (fun r => ∫ a, expense D P σ h x (atAmp r a) (high r) ∂Lax641446.PrimaryScoreLaw.amplitude) := by
  obtain ⟨m,bd⟩ := Lax641446Proofs.EndpointCosts.expense_range D P σ ms h mh
  have am : Measurable (fun z : Predicate b × ℝ => atAmp z.1 z.2) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have f {a a' : Predicate b × ℝ → Setting b} (ma : Measurable a) (ma' : Measurable a') :
      Regular (fun z => expense D P σ h x (a z) (a' z)) := ⟨m.comp (measurable_const.prodMk (ma.prodMk ma')),1,
        fun z => (abs_of_nonneg (bd x _ _).1).le.trans (bd x _ _).2⟩
  let Q := vertical M none
  exact ⟨amplitude_mean Q (fun r a => expense D P σ h x (low r) (atAmp r a)) (f ((measurable_of_finite low).comp measurable_fst) am),
    amplitude_mean Q (fun r a => expense D P σ h x (atAmp r a) (high r)) (f am ((measurable_of_finite high).comp measurable_fst))⟩
end
end Lax641446Proofs.WidthModeCosts
