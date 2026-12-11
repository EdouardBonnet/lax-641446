import Lax641446.FormulaSoundness
import Lax641446Proofs.WidthPayments
import Lax641446Proofs.VerticalPayments
import Lax641446Proofs.AnalyticSoundness

namespace Lax641446Proofs.FormulaSoundness
open MeasureTheory Lax641446.RoundedScores Lax641446.FormulaComparisons Lax641446.ScoreFunding
open Lax641446.PrimaryHistories Lax641446.FormulaHistory Lax641446.FormulaSchedule Lax641446.GapReduction
open Lax641446.FiniteWeights Lax641446.FormulaCapture Lax641446.PrimaryPresentations Lax641446.DeletedOrientation
open Lax641446.EntropyRounding Lax641446.ExteriorSelection Lax641446.GradientEnvelope Lax641446.AdaptiveEndpoints Lax641446.SignedLookups
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
variable {q : ℕ} {hq : 0<q} {mix : ℝ}

private theorem same_mass (Z : Construction q hq mix) (F : Formula) (A : Lax641446.SharedStages.Family Z.plan (Z.tests F).M)
    (j : Fin Z.calibration.stages) (d : Lax641446.GradientChain.Frame Z.plan j) (hp : 0<(choice Z.plan j).batch)
    (h : Score (Z.tests F).bits → Bool) :
    Lax641446.PredicateSignal.mass (A.test j) (Z.tests F).sampler h (gamma q) (Z.tests F).M.bound=
    Lax641446.PredicateSignal.mass (tested (Z.tests F).M d hp) (Z.tests F).sampler h (gamma q) (Z.tests F).M.bound := by
  obtain ⟨split,hs,e⟩ := A.actual j
  rw [e]
  unfold Lax641446.PredicateSignal.mass Lax641446.SharedLookupKernel.response Lax641446.SharedLookupKernel.value
    Lax641446.SharedLookupKernel.backgroundLaw
  rfl


private theorem assemble {b k : ℕ} {U : Lax641446.ScoreFunding.Parameters}
    {H : Lax641446.FundedHistory.Plan U k} {M : Tests b} (D : Lax641446.ForcedProjections.Test H M)
    (P : Lax641446.PresentedTrials.Sampler M k)
    (σ : Lax641446.ForcedProjections.History H M → Lax641446.AdaptiveSlot.Descriptor D)
    (h : Score b → Bool) (mh : Measurable h) (γ Δ I T ν : ℝ)
    (hγ : 0<γ) (hΔ : 0≤Δ)
    (params : 16/γ≤M.upper ∧ 8*M.lower*(T+1)≤I ∧ 80*Δ/γ≤I*M.p/2 ∧
      (M.upper*M.p/M.error+1)*((16*(Fintype.card (Lax641446.WidthThreshold.Vertical M):ℝ)+
        80*(Fintype.card (Lax641446.WidthThreshold.Ordered M):ℝ))*Δ/γ)≤2*M.lower*M.p*(T+1)) :
    let η := Measure.pi (raw (h:=halves H.history) P.primary)
    let v := outer H P h
    let w := width D P σ h
    let g := Lax641446.SharedLookupKernel.response D P h
    let L := Lax641446.CommonWidthLoss.amplitudeLoss D P σ h
    (Integrable v η ∧ (∀ x, 0≤v x) ∧ (∫ x, v x ∂η)≤(T+1)*ν) →
    (Integrable (Lax641446.PredicateSignal.mass D P h γ M.bound) η ∧
      I*M.p*ν≤∫ x, Lax641446.PredicateSignal.mass D P h γ M.bound x ∂η) →
    ((∀ x r, Integrable (fun a => max (|g x r a|-w x r) 0) Lax641446.PrimaryScoreLaw.amplitude) ∧
      Integrable L η ∧ (∫ x, L x ∂η)≤40*Δ*ν ∧
      ∀ o, Integrable (fun x => Lax641446.WidthThreshold.downward (Lax641446.WidthThreshold.ordered M o) (w x)) η ∧
        (∫ x, Lax641446.WidthThreshold.downward (Lax641446.WidthThreshold.ordered M o) (w x) ∂η)≤20*Δ*ν) →
    (∃ e : Lax641446.WidthThreshold.Vertical M → Labels b k H.history → ℝ, ∀ s,
      Integrable (e s) η ∧ (∀ x, 0≤e s x) ∧ (∫ x, e s x ∂η)≤4*Δ*ν ∧
        ∀ x, mean (Lax641446.WidthThreshold.vertical M s) (fun r => |w x r|)≤
          4*Lax641446.WidthThreshold.target M s*v x+e s x) →
    Nonempty (Lax641446.WidthThreshold.Data M T ν (Labels b k H.history)) := by
  dsimp only
  intro v signal cost vertical
  obtain ⟨e,vert⟩ := vertical
  refine ⟨{ law := Measure.pi (raw (h:=halves H.history) P.primary)
            probability := inferInstance
            amplitude := Lax641446.PrimaryScoreLaw.amplitude
            amplitude_probability := inferInstance
            v := outer H P h
            width := width D P σ h
            g := Lax641446.SharedLookupKernel.response D P h
            γ := γ
            Δ := Δ
            intensity := I
            gamma_pos := hγ
            delta_nonneg := hΔ
            upper := params.1
            lower := params.2.1
            delta_signal := params.2.2.1
            delta_error := params.2.2.2
            v_nonneg := v.2.1
            v_int := v.1
            v_mean := v.2.2
            signal_int := signal.1
            signal := signal.2
            g_measurable := ?_
            loss_int := cost.1
            width_loss_int := cost.2.1
            width_loss := cost.2.2.1
            vertical_error := e
            vertical_int := fun s => (vert s).1
            vertical_nonneg := fun s => (vert s).2.1
            vertical_bound := fun s => (vert s).2.2.2
            vertical_mean := fun s => (vert s).2.2.1
            order_int := fun o => (cost.2.2.2 o).1
            order_mean := fun o => (cost.2.2.2 o).2 }⟩
  intro z r
  exact Measurable.of_uncurry_left (f:=fun x a => Lax641446.SharedLookupKernel.response D P h x r a) (x:=z)
    (Lax641446Proofs.PredicateSignal.measurable D P h mh r)

/--
---
conclusion: Lax641446.FormulaSoundness.widths
---
Use the same stage, exterior law and smoothed lookup for the amplitude
signal and all three width estimates. Its tested sub-batch and full
batch have identical preceding stages, stage scale and deleted-score
kernel. Thus the good-stage response supplies exactly the threshold
signal, with the constants from the fixed formula schedule.
-/
theorem widths (Z : Construction q hq mix) (F : Formula) (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (positive : 0<variance (Z.tests F) (Z.grid F) h)
    (low : Lax641446.FormulaComparisons.Estimates Z.plan (Z.tests F) h (variance (Z.tests F) (Z.grid F) h)) :
    Nonempty (Lax641446.WidthThreshold.Data (Z.tests F).M (100*q) (variance (Z.tests F) (Z.grid F) h)
      (Labels (Z.tests F).bits Z.calibration.common.queries Z.plan.history)) := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let M := (Z.tests F).M
  let ν := variance (Z.tests F) (Z.grid F) h
  obtain ⟨A,j,d,good,hInt,hs⟩ := Lax641446Proofs.PredicateSignal.good_stage Z F h mh positive low
  have seq : H.choices.reverse=before H j++choice H j::afterStage H j := by
    simp only [before,choice,afterStage,List.getElem_cons_drop,List.take_append_drop]
  have hp := (Lax641446Proofs.FundedHistory.at_stage H _ _ _ seq).batch_pos
  have γpos : 0<gamma q := (Lax641446Proofs.FormulaSchedule.controls q hq).2.2.2.2.2.2.2.1
  apply assemble (tested M d hp) P (descriptor (M:=M) d h) h mh (gamma q) (Z.calibration.delta:ℝ)
    (intensity q) (T q) ν γpos (by exact_mod_cast Z.calibration.delta_pos.le)
    (Lax641446Proofs.FormulaSchedule.width_bounds Z.calibration (Z.tests F))
  · have v := (Lax641446Proofs.GradientEnvelope.means Z F h mh ν low).2.2.2
    exact ⟨v.1,fun x => (v.2.1 x).2,v.2.2.1.le.trans v.2.2.2⟩
  · rw [←same_mass Z F A j d hp h]
    exact ⟨hInt,hs⟩
  · exact Lax641446Proofs.WidthPayments.bounds Z F h mh ν positive.le low d good hp
  · exact Lax641446Proofs.VerticalPayments.bound Z F h mh ν positive.le low d good hp

/--
---
conclusion: Lax641446.FormulaSoundness.negative
---
Use the primitive bit system and field gap of the unsatisfiable formula.
The common schedule supplies the numerical tolerances and rare-event
parameters. For each positive-variance low-cost lookup use its actual
exterior as the probability space and the threshold data just proved.
-/
theorem negative (Z : Construction q hq mix) (F : Formula) (no : ¬Satisfiable F)
    (estimates : ∀ h : Score (Z.tests F).bits → Bool, Measurable h →
      (Z.source F).comparison.average (fun s v => disagree (h ((Z.source F).first s v)) (h ((Z.source F).second s v)))≤100*q*variance (Z.tests F) (Z.grid F) h →
      Lax641446.FormulaComparisons.Estimates Z.plan (Z.tests F) h (variance (Z.tests F) (Z.grid F) h)) :
    Lax641446.AnalyticSoundness.Negative (Z.source F) q := by
  let E := Z.tests F
  refine ⟨E.D,Lax641446.FormulaTests.tolerance,E.M,E.source,?_,?_,E.no no,E.parameters,?_⟩
  · rw [E.tolerance_eq]
    exact ⟨Z.calibration.common.tolerance_pos.le,Z.calibration.common.tolerance_small⟩
  · intro j
    rw [E.tolerance_eq]
    exact E.slack j
  · intro h mh
    dsimp only
    intro pos low
    exact ⟨Labels E.bits Z.calibration.common.queries Z.plan.history,inferInstance,widths Z F h mh pos (estimates h mh low)⟩

/--
---
conclusion: Lax641446.FormulaSoundness.experiments
---
Choose the fixed schedule and its formula-dependent score construction.
Keep its common grid sizes and comparison bound and its satisfying
witnesses. Apply exterior soundness to all its low-cost estimates on
unsatisfiable formulas.
-/
theorem experiments (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (Z : Construction q hq mix) (W : ℚ) (a R m : ℕ),
      (∀ F, (Z.grid F).coding.arity=a ∧ (Z.grid F).coding.radius=R ∧ (Z.grid F).coding.mesh=m) ∧
      (∀ F, (Z.source F).comparison.average (fun _ _ => 1)≤(W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (Z.source F)) ∧
      (∀ F, ¬Satisfiable F → Lax641446.AnalyticSoundness.Negative (Z.source F) q) := by
  obtain ⟨Z,W,a,R,m,grid,mass,yes,low⟩ := Lax641446Proofs.FormulaComparisons.instances q hq mix hm
  exact ⟨Z,W,a,R,m,grid,mass,yes,fun F no => negative Z F no (low F)⟩
end
end Lax641446Proofs.FormulaSoundness
