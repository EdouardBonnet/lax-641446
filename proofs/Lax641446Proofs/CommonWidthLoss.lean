import Lax641446.CommonWidthLoss
import Lax641446Proofs.WidthModeCosts
import Lax641446Proofs.ScorePathEndpoints

namespace Lax641446Proofs.CommonWidthLoss
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ForcedProjections
open Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.PrimaryHistories Lax641446.SignedLookups Lax641446.EndpointCosts
open Lax641446.WidthThreshold Lax641446.EntropyRounding Lax641446.CommonWidthLoss
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

theorem positive_div (a b s : ℝ) (sc : 0≤s) : max (a/s-b/s) 0=max (a-b) 0/s := by
  calc
    _ = max ((a-b)/s) (0/s) := by rw [zero_div,sub_div]
    _ = _ := max_div_div_right sc _ _

theorem at_setting (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (e : Setting b) : Regular (smoothed D σ h e) := by
  obtain ⟨m,bd⟩ := Lax641446Proofs.SignedLookups.smoothed_range D P σ ms h mh
  exact ⟨m.comp (measurable_const.prodMk measurable_id),1,fun z => (abs_of_nonneg (bd e z).1).le.trans (bd e z).2⟩

/--
---
conclusion: Lax641446.CommonWidthLoss.ordered
---
For a fixed predicate pair compare the upper endpoints in forward order
and the lower endpoints in reverse order. The positive part of the width
difference is bounded by these two smoothed losses. Average over the
prescribed ordered coupling, keeping the same exterior for both terms.
-/
theorem ordered (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h)
    (sc : 0<D.stage.scale) (x : Labels b k H.history) (j : Ordered M) :
    downward (Lax641446.WidthThreshold.ordered M j) (width D P σ h x)≤
      (cost D P σ h (.inr (.inl (j,true))) x+cost D P σ h (.inr (.inl (j,false))) x)/D.stage.scale := by
  let μ := (Lax641446.ExteriorHistories.law H P x).prod D.indexLaw
  let s := D.stage.scale
  let Q := Lax641446.WidthThreshold.ordered M j
  let E := expense D P σ h x
  let V := smoothed D σ h
  let W := fun r => Lax641446.ScorePathEndpoints.width μ (V (low r)) (V (high r))
  have p := (Lax641446Proofs.ExteriorHistories.history H P x).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pr : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.ExteriorHistories.law H P x).prod D.indexLaw))
  have vi e : Integrable (V e) μ := (at_setting D P σ ms h mh e).integrable _
  have one (p : Predicate b × Predicate b) : max (width D P σ h x p.1-width D P σ h x p.2) 0≤
      (E (high p.1) (high p.2)+E (low p.2) (low p.1))/s := by
    change max (W p.1/s-W p.2/s) 0≤_
    rw [positive_div _ _ s sc.le]
    exact div_le_div_of_nonneg_right (Lax641446Proofs.ScorePathEndpoints.ordered μ (V (low p.1)) (V (high p.1))
      (V (low p.2)) (V (high p.2)) (vi _) (vi _) (vi _) (vi _)) sc.le
  have bound := Lax641446Proofs.PrefixLaws.mean_mono Q one
  have vals := Lax641446Proofs.WidthModeCosts.ordered D P σ h x j
  rw [Lax641446Proofs.PrefixLaws.mean_div,Lax641446Proofs.PrefixLaws.mean_add] at bound
  rw [vals.1,vals.2]
  exact bound

/--
---
conclusion: Lax641446.CommonWidthLoss.amplitude
---
Average the amplitude sandwich over the common smoothed background and
an independent second amplitude. The ordinary amplitude marginal equals
the coarse lookup, so centering gives the actual amplitude response.
Each of the two amplitude-mode losses occurs twice. Finally integrate
over the conjunction law.
-/
theorem amplitude (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h)
    (sc : 0<D.stage.scale) (x : Labels b k H.history) :
    amplitudeLoss D P σ h x≤2*(cost D P σ h (.inr (.inr true)) x+cost D P σ h (.inr (.inr false)) x)/D.stage.scale := by
  let μ := (Lax641446.ExteriorHistories.law H P x).prod D.indexLaw
  let amps := Lax641446.PrimaryScoreLaw.amplitude
  let Q := vertical M none
  let s := D.stage.scale
  let V := smoothed D σ h
  let E := expense D P σ h x
  have p := (Lax641446Proofs.ExteriorHistories.history H P x).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pr : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.ExteriorHistories.law H P x).prod D.indexLaw))
  have pa : IsProbabilityMeasure amps := inferInstanceAs (IsProbabilityMeasure Lax641446.PrimaryScoreLaw.amplitude)
  have vi e : Integrable (V e) μ := (at_setting D P σ ms h mh e).integrable _
  have sm := Lax641446Proofs.SignedLookups.smoothed_range D P σ ms h mh
  have ex := Lax641446Proofs.EndpointCosts.expense_range D P σ ms h mh
  let u := fun r => ∫ a, E (low r) (atAmp r a) ∂amps
  let v := fun r => ∫ a, E (atAmp r a) (high r) ∂amps
  have one (r) : (∫ a, max (|Lax641446.SharedLookupKernel.response D P h x r a|-width D P σ h x r) 0 ∂amps)≤
      2*(u r+v r)/s := by
    let A := fun a => V (atAmp r a)
    let lo := V (low r)
    let hi := V (high r)
    let c := Lax641446.ScorePathEndpoints.center μ amps A
    let w := Lax641446.ScorePathEndpoints.width μ lo hi
    have ma : Measurable (atAmp r) := measurable_const.prodMk measurable_id
    have rg : Regular (Function.uncurry A) := ⟨sm.1.comp ((ma.comp measurable_fst).prodMk measurable_snd),1,
      fun z => (abs_of_nonneg (sm.2 (atAmp r z.1) z.2).1).le.trans (sm.2 _ _).2⟩
    have av := Lax641446Proofs.PrimaryHistories.regular_average μ rg
    have loss {f g : ℝ → Setting b} (mf : Measurable f) (mg : Measurable g) : Integrable (fun a => E (f a) (g a)) amps :=
      (show Regular (fun a => E (f a) (g a)) from ⟨ex.1.comp (measurable_const.prodMk (mf.prodMk mg)),1,
        fun a => (abs_of_nonneg (ex.2 x _ _).1).le.trans (ex.2 x _ _).2⟩).integrable _
    have bound := Lax641446Proofs.ScorePathEndpoints.amplitude μ amps lo hi A (vi _) (vi _) (fun a => vi _)
      (av.integrable _) (loss measurable_const ma) (loss ma measurable_const)
    have amp (a) : (∫ y, A a y ∂μ)=Lax641446.SharedLookupKernel.value D P h x r a :=
      Lax641446Proofs.SignedLookups.amplitude D P σ ms h mh x r a
    have center (a) : c a/s=Lax641446.SharedLookupKernel.response D P h x r a := by
      change ((∫ y, A a y ∂μ)-(∫ a', (∫ y, A a' y ∂μ) ∂amps))/s=_
      simp only [amp]
      rfl
    have eq (a) : max (|Lax641446.SharedLookupKernel.response D P h x r a|-width D P σ h x r) 0=max (|c a|-w) 0/s := by
      rw [←center,abs_div,abs_of_pos (show 0<s from sc)]
      exact positive_div _ _ _ sc.le
    simp_rw [eq]
    rw [integral_div]
    exact div_le_div_of_nonneg_right bound sc.le
  have result := Lax641446Proofs.PrefixLaws.mean_mono Q one
  rw [Lax641446Proofs.PrefixLaws.mean_div,Lax641446Proofs.PrefixLaws.mean_scale,Lax641446Proofs.PrefixLaws.mean_add] at result
  obtain ⟨lc,rc⟩ := Lax641446Proofs.WidthModeCosts.amplitude D P σ ms h mh x
  rw [lc,rc]
  exact result
end
end Lax641446Proofs.CommonWidthLoss
