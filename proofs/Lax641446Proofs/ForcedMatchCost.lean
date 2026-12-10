import Lax641446.ForcedMatchCost
import Lax641446Proofs.MatchedBudget

namespace Lax641446Proofs.ForcedMatchCost
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.MatchedGradients Lax641446.DeletedOrientation Lax641446.MarkedTrials Lax641446.MatchedBudget
open Lax641446.AdaptiveSlot Lax641446.ForcedMatchCost Lax641446.FiniteWeights
noncomputable section
open scoped Classical
variable {b k n r : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

/--
---
conclusion: Lax641446.ForcedMatchCost.transfer
---
Apply the exact ordinary-to-forced match identity at every tested slot.
All tags have the same positive matching probability. Sum the identities,
divide by the subbatch size and the matching probability, and move the
finite sum through the ordinary history integral.
-/
theorem transfer (D : Test H M) (P : Sampler M k) (cnt : n+r=D.count) (m : Mode M)
    (σ : History H M → Descriptor D) (ms : Measurable σ)
    (stable : ∀ (i : Fin n) y z, σ (Lax641446.RedrawnSlot.redraw D ((i.castAdd r).cast cnt) (y,z))=σ y)
    (f : Fin n → History H M → ℝ) (mf : ∀ i, Measurable (f i)) (C : Fin n → ℝ) (cap : ∀ i y, |f i y|≤C i)
    (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) :
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    average D P cnt m σ f=∫ y, ((∑ i : Fin n, matched D ((i.castAdd r).cast cnt) m σ (f i) y)/n)/β ∂ρ := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
  let idx := fun i : Fin n => (i.castAdd r).cast cnt
  let G := fun i => matched D (idx i) m σ (f i)
  let X := fun (i : Fin n) (z : History H M × Fresh b k) => f i (Lax641446.AdaptiveSlot.draw D (idx i) m σ z.1 z.2)
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have gi i : Integrable (G i) ρ := (Lax641446Proofs.AdaptiveSlot.matched_regular D P (idx i) m σ ms (f i) (mf i) (C i) (cap i)).integrable _
  have link i : (∫ y, G i y ∂ρ)=β*(∫ z, X i z ∂ρ.prod (freshLaw P m)) :=
    Lax641446Proofs.AdaptiveSlot.ordinary D P (idx i) m σ ms (stable i) (f i) (mf i) (C i) (cap i)
  change (∑ i, ∫ z, X i z ∂ρ.prod (freshLaw P m))/(n:ℝ)=∫ y, ((∑ i, G i y)/(n:ℝ))/β ∂ρ
  rw [integral_div,integral_div,integral_finsetSum _ (fun i _ => gi i)]
  simp only [link,←Finset.mul_sum]
  have nz : β ≠ 0 := ne_of_gt pos
  simp [div_eq_mul_inv, mul_left_comm, mul_comm, nz]

/--
---
conclusion: Lax641446.ForcedMatchCost.bound
---
Use the actual gradient defect as the full-state observable at every
tested slot. Redrawing a tested slot preserves the reference descriptor.
The average ordinary matching indicators multiply this common defect by
the empirical match frequency. Its funded integral has the bound already
proved at the selected stage.
-/
theorem bound {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j)
    (good : Lax641446.SelectedStage.orientationCost Z.plan (Z.tests F).sampler h d≤Z.calibration.delta*ν) :
    ∃ hp : 0<(choice Z.plan j).batch, ∀ m : Mode (Z.tests F).M,
      average (full (Z.tests F).M d hp) (Z.tests F).sampler (split (Z.tests F).M d hp) m (descriptor d h) (fun _ => loss d h)
        ≤4*Z.calibration.delta*ν := by
  let H := Z.plan
  let M := (Z.tests F).M
  let P := (Z.tests F).sampler
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let n := (choice H j).batch
  let r := rest H j
  obtain ⟨hp,cap⟩ := Lax641446Proofs.MatchedBudget.orientation Z F h mh ν hn low d good
  let t := full M d hp
  let cnt := Lax641446.MatchedBudget.split M d hp
  let idx := fun i : Fin n => (i.castAdd r).cast cnt
  let β := beta M (2^(endSize Z.calibration.common.queries 0 t.pre)) t.stage.rate
  have pos : 0<β := (Lax641446Proofs.MatchedBudget.payment Z F h mh ν hn low d).choose_spec.1
  have s := Lax641446Proofs.DeletedOrientation.stable d P h mh
  have rf := Lax641446Proofs.MatchedBudget.loss_regular H P d h mh
  have fixed (i : Fin n) (x : History H M) (v : Lax641446.RedrawnSlot.Payload t) :
      descriptor d h (Lax641446.RedrawnSlot.redraw t (idx i) (x,v))=descriptor d h x := (s.2 i x v).2
  refine ⟨hp,fun m => ?_⟩
  have link := transfer t P cnt m (descriptor d h) s.1 fixed (fun _ => loss d h)
    (fun _ => rf.1) (fun _ => rf.2.choose) (fun _ => rf.2.choose_spec) pos
  refine link.le.trans ((le_of_eq ?_).trans (cap m).2)
  apply integral_congr_ae
  filter_upwards with x
  have bit (i : Fin n) : matched t (idx i) m (descriptor d h) (loss d h) x=
      loss d h x*indicator (tagMatch m (descriptor d h x) (Lax641446.SharedSlotPath.sample t (idx i) x)) := by
    simp only [matched,tagMatch,indicator,decide_eq_true_eq,mul_ite,mul_one,mul_zero]
    split <;> split <;> first | rfl | contradiction
  change ((∑ i : Fin n, matched t (idx i) m (descriptor d h) (loss d h) x)/n)/β=loss d h x*ratio d hp h m x
  simp only [bit,←Finset.mul_sum,ratio,frequency,mul_div_assoc]
  rfl

end
end Lax641446Proofs.ForcedMatchCost
