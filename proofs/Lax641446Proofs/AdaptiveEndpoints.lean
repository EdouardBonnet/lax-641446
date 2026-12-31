import Lax641446.AdaptiveEndpoints
import Lax641446Proofs.DeletedOrientation
import Lax641446Proofs.AdaptiveSlot

namespace Lax641446Proofs.AdaptiveEndpoints
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.DeletedOrientation Lax641446.AdaptiveEndpoints Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private theorem uniform_sum {J : ℕ} (g : (Fin J → Bool) → ℝ) :
    (∑ d, g d)=(2:ℝ)^J * ∫ d, g d ∂(Lax641446.PrimaryScoreLaw.pmf (Lax641446.FourCalibration.uniform (Fin J → Bool) inferInstance)).toMeasure := by
  rw [Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  simp only [Lax641446.EntropyRounding.mean,Lax641446.FourCalibration.uniform,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,←Finset.mul_sum]
  field_simp

/--
---
conclusion: Lax641446.AdaptiveEndpoints.domination
---
Fix the ordinary history and the independently selected slot. For each
descriptor integrate the resulting nonnegative endpoint observable over
the fresh path data. The selected descriptor contributes one term to the
sum over all descriptors. The uniform mean of that sum is the funded
law, since both lookups use the same trial replacement map.
-/
theorem domination (D : Test H M) (P : Sampler M k) (m : Mode M) (side : Bool)
    (σ : History H M → Descriptor D) (ms : Measurable σ) (f : History H M → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ y, |f y|≤C) (nn : ∀ y, 0≤f y) :
    expectation D P m side σ f ≤ (2:ℝ)^(2^(endSize k 0 D.pre)) * ∫ x, f x ∂(uniformTest D m side).forcedLaw P := by
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let B := ρ.prod D.indexLaw
  let δ := (Lax641446.PrimaryScoreLaw.pmf (Lax641446.FourCalibration.uniform (Descriptor D) inferInstance)).toMeasure
  let η := freshLaw P m
  let J := 2^(endSize k 0 D.pre)
  let N := (2:ℝ)^J
  let α := History H M × Fin D.count
  let E := Lax641446.ForcedHistory.rebuild (k:=k) D.pre D.stage D.post D.split D.slot (some (m,side))
  let G := fun a : α => fun e : Descriptor D × Fresh b k => f (E (a,e))
  let A := fun a : α => fun v : Fresh b k => G a (σ a.1,v)
  have pρ : IsProbabilityMeasure ρ := (Lax641446.FrozenScoreExperiment.bounds P 0 H.history).1
  have pi : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
  have pδ : IsProbabilityMeasure δ := inferInstanceAs (IsProbabilityMeasure (Lax641446.PrimaryScoreLaw.pmf _).toMeasure)
  have pη : IsProbabilityMeasure η := by unfold η freshLaw; infer_instance
  have pb : IsProbabilityMeasure B := inferInstanceAs (IsProbabilityMeasure (ρ.prod D.indexLaw))
  have mp : MeasurePreserving E (B.prod (δ.prod η)) ((uniformTest D m side).forcedLaw P) :=
    (Lax641446.ForcedHistory.distribution H P D.pre D.stage D.post D.split D.pos D.slot (some (m,side))).1
  have rg : Regular (Function.uncurry G) := (show Regular f from ⟨mf,C,cap⟩).comp mp.measurable
  have ra : Regular (Function.uncurry A) := rg.comp (measurable_fst.prodMk
    ((ms.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  let g := fun a : α => ∫ e, G a e ∂δ.prod η
  let a := fun z : α => ∫ v, A z v ∂η
  have gi : Integrable g B := (Lax641446Proofs.PrimaryHistories.regular_average (δ.prod η) rg).integrable _
  have ai : Integrable a B := (Lax641446Proofs.PrimaryHistories.regular_average η ra).integrable _
  have eq : (∫ z, g z ∂B)=∫ y, f y ∂(uniformTest D m side).forcedLaw P := by
    rw [←Lax641446Proofs.PrimaryPresentations.pushed mp f mf]
    exact (integral_prod _ (rg.integrable _)).symm
  change (∫ z, a z ∂B)≤N*_
  rw [←eq,←integral_const_mul]
  apply integral_mono ai (gi.const_mul N)
  intro z
  let t := fun d : Descriptor D => ∫ v, G z (d,v) ∂η
  have select : t (σ z.1)≤∑ d, t d := Finset.single_le_sum (fun d _ => integral_nonneg (fun v => nn _)) (Finset.mem_univ _)
  have sectionReg : Regular (G z) := rg.comp (measurable_const.prodMk measurable_id)
  change t (σ z.1)≤N*∫ e, G z e ∂δ.prod η
  rw [integral_prod _ (sectionReg.integrable _)]
  exact select.trans_eq (uniform_sum t)

/--
---
conclusion: Lax641446.AdaptiveEndpoints.funded
---
Apply the fixed-endpoint comparison to the same tested slots and the
same rebuilding rule. Its weight includes the reciprocal of the number
of descriptors, canceling the cost of selecting the deleted orientation.
The estimates hold at both endpoints of every mode.
-/
theorem funded {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (low : Estimates Z.plan (Z.tests F) h ν)
    {j : Fin Z.calibration.stages} (d : Frame Z.plan j) (pos : 0<(choice Z.plan j).batch)
    (m : Mode (Z.tests F).M) (side : Bool) :
    expectation (tested (Z.tests F).M d pos) (Z.tests F).sampler m side (descriptor d h) (difference Z.plan j h)
      ≤ (choice Z.plan j).scale * Z.calibration.delta * ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let D := tested (Z.tests F).M d pos
  let J := 2^(endSize Z.calibration.common.queries 0 D.pre)
  let N := (2:ℝ)^J
  let s := ((choice H j).scale:ℝ)
  let Δ := (Z.calibration.delta:ℝ)
  let f := difference (M:=(Z.tests F).M) H j h
  have rc := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j j h mh
  have rf := Lax641446Proofs.ForcedProjections.noise_range (H:=H) P j (j+1) h mh
  have mf : Measurable f := continuous_abs.measurable.comp (rc.1.sub rf.1)
  have cap (y) : |f y|≤1 := by
    simp only [f,difference,abs_abs]
    exact abs_sub_le_iff.mpr ⟨by linarith [(rc.2 y).2,(rf.2 y).1],by linarith [(rc.2 y).1,(rf.2 y).2]⟩
  have sel := Lax641446.AdaptiveEndpoints.domination D P m side (descriptor d h) (Lax641446.DeletedOrientation.stable d P h mh).1 f mf 1 cap (fun _ => abs_nonneg _)
  obtain ⟨eq,hp,size,comp⟩ := low.stage j (some (.inr (some (m,side))))
  have time : (before H j).length=j.val := by simpa only [pre,List.length_map] using d.time
  rw [time] at comp
  have paid : (∫ y, f y ∂(uniformTest D m side).forcedLaw P)≤s*Δ/N*ν := comp
  have posN : 0<N := pow_pos (by norm_num) _
  refine sel.trans ((mul_le_mul_of_nonneg_left paid posN.le).trans_eq ?_)
  change N*(s*Δ/N*ν)=s*Δ*ν
  field_simp

end
end Lax641446Proofs.AdaptiveEndpoints
