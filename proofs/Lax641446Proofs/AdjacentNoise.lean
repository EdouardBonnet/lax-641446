import Lax641446.AdjacentNoise
import Lax641446Proofs.HistoryVariation
import Lax641446Proofs.WeightedComparison

namespace Lax641446Proofs.AdjacentNoise
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.AdjacentNoise
open scoped Classical NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

private theorem noise_m (js : List Stage) (t : ℕ) : Measurable (fun z : WorldPair M k js => Lax641446.HistoryNoise.shift Fin.elim0 js t z.1.2 z.2) := by
  apply measurable_pi_lambda
  intro w
  exact (Lax641446Proofs.HistoryNoise.measurable (M:=M) (k:=k) Fin.elim0 js t w).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem score_m (H : Plan U k) (P : Sampler M k) (j t : ℕ) :
    Measurable (score (M:=M) (k:=k) H.history j t) := by
  let noise := fun i => fun z : WorldPair M k H.history => Lax641446.HistoryNoise.shift Fin.elim0 H.history i z.1.2 z.2
  have m : Measurable (score (M:=M) (k:=k) H.history j j) := Lax641446Proofs.CumulativeComparison.measurable_pair H P j true
  have eq : score (M:=M) (k:=k) H.history j t = score H.history j j - noise j + noise t := by
    funext z w
    simp only [score,noise,Pi.add_apply,Pi.sub_apply,add_sub_cancel_right]
  rw [eq]
  exact (m.sub (noise_m H.history j)).add (noise_m H.history t)

private theorem reads {a : ℕ} (H : Plan U k) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (j t : ℕ) (z : WorldPair M k H.history) (w v : Assignment b)
    (eq : restrictBits (Lax641446Proofs.CumulativeComparison.names H fit z true) w=
      restrictBits (Lax641446Proofs.CumulativeComparison.names H fit z true) v) : score H.history j t z w=score H.history j t z v := by
  have base : score H.history j j z w=score H.history j j z v :=
    Lax641446Proofs.CumulativeComparison.local_rows H fit j z true w v eq
  have rows := Lax641446Proofs.CumulativeComparison.split_rows fit (ending Fin.elim0 H.history z.1.1) (ending Fin.elim0 H.history z.1.2) eq
  have cell : Lax641446.ScoreCells.cell (ending Fin.elim0 H.history z.1.2) w=Lax641446.ScoreCells.cell (ending Fin.elim0 H.history z.1.2) v :=
    congrArg (Lax641446.ScoreCells.number _) rows.2
  have nd (u) : Lax641446.HistoryNoise.shift Fin.elim0 H.history u z.1.2 z.2 w=Lax641446.HistoryNoise.shift Fin.elim0 H.history u z.1.2 z.2 v := by
    rw [Lax641446Proofs.HistoryNoise.localization,Lax641446Proofs.HistoryNoise.localization,cell]
  simp only [score,Pi.add_apply] at base ⊢
  rw [nd j] at base
  exact congrArg₂ (·+·) (add_right_cancel base) (nd t)

private theorem bool_bound (c : Bool) : ‖indicator c‖≤1 := by cases c <;> norm_num [indicator]
private theorem binary (u v : Bool) : |indicator u-indicator v|=disagree u v := by cases u <;> cases v <;> norm_num [indicator,disagree]

private theorem compare_averages {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure X) (η : Measure Y) [IsProbabilityMeasure Q] [IsProbabilityMeasure η] (f g : X × Y → Bool)
    (mf : Measurable f) (mg : Measurable g) :
    let d := fun z => disagree (f z) (g z)
    Integrable d (Q.prod η) ∧
      (∫ x, |(∫ y, indicator (f (x,y)) ∂η) - ∫ y, indicator (g (x,y)) ∂η| ∂Q) ≤ ∫ z, d z ∂Q.prod η := by
  let u := fun F : X × Y → Bool => fun z => indicator (F z)
  have integ (F : X × Y → Bool) (mF : Measurable F) : Integrable (u F) (Q.prod η) :=
    Integrable.of_bound ((measurable_of_finite indicator).comp mF).aestronglyMeasurable 1 (.of_forall fun z => bool_bound _)
  have fiber (F : X × Y → Bool) (mF : Measurable F) (x : X) : Integrable (fun y => u F (x,y)) η :=
    Integrable.of_bound (((measurable_of_finite indicator).comp mF).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 (.of_forall fun z => bool_bound _)
  let d := fun z => u f z-u g z
  have id : Integrable d (Q.prod η) := (integ f mf).sub (integ g mg)
  have same : (fun z => disagree (f z) (g z))=fun z => |d z| := funext fun z => (binary _ _).symm
  dsimp only
  rw [same]
  refine ⟨id.abs,?_⟩
  rw [integral_prod _ id.abs]
  have e (x : X) : (∫ y, indicator (f (x,y)) ∂η)-(∫ y, indicator (g (x,y)) ∂η)=∫ y, d (x,y) ∂η := (integral_sub (fiber f mf x) (fiber g mg x)).symm
  simp only [e]
  exact integral_mono id.integral_prod_left.abs id.abs.integral_prod_left (fun _ => abs_integral_le_integral_abs)

/--
---
conclusion: Lax641446.AdjacentNoise.realized
---
Use the same history, all preceding noises and the same terminal lists
on both sides. Only the new smoothing coordinate changes a witness's
score. Its absolute value is bounded by its radius even after rebuilding
the history. For a Boolean lookup, averaging over the noise and applying
the triangle inequality gives the smoothed comparison bound.
-/
theorem realized (H : Plan U k) (P : Sampler M k) (j : ℕ) (valid : j<U.stages)
    (Q : Measure (History M k H.history)) [IsProbabilityMeasure Q] (c : ℝ≥0) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (B : ℝ)
    (bound : ∀ᵐ x ∂Q, ∀ w, |Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history (j+1) x w|≤B)
    (room : ∀ t ∈ [j,j+1], B + Lax641446.HistoryNoise.budget H.history H.radius t≤R) :
    let μ := Q.prod (Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius)
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)=c ∧
      (∀ g : Score b → Score b → ℝ, Measurable (Function.uncurry g) →
        Integrable (fun z => g (score H.history j j z) (score H.history j (j+1) z)) μ →
        S.raw g=c*∫ z, g (score H.history j j z) (score H.history j (j+1) z) ∂μ) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)≤c*H.radius (j+1)) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*(∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ S.raw (fun X Y => disagree (h X) (h Y)) := by
  let η := Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius
  let μ := Q.prod η
  have stages := Lax641446Proofs.FundedHistory.stages H
  have radii := Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius (fun i => (stages.2.2.2 i).1)
  have : IsProbabilityMeasure η := radii.1
  let t := fun (side : Bool) => if side then j+1 else j
  let X : Lax641446.NamedComparison.Sample b a (WorldPair M k H.history) :=
    ⟨μ,inferInstance,Lax641446Proofs.CumulativeComparison.names H fit,(fun side => score H.history j (t side)),
      Lax641446Proofs.CumulativeComparison.named H fit,(fun side => score_m H P j _),(fun z side w v hh => reads H fit j (t side) z w v hh)⟩
  have numeric : ∀ᵐ z ∂X.law, ∀ side w, |X.score side z w|≤R := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=Q) (ν:=η)).ae bound,
      (Measure.quasiMeasurePreserving_snd (μ:=Q) (ν:=η)).ae radii.2] with z hz hn side w
    have mem : t side∈[j,j+1] := by cases side <;> simp [t]
    exact ((abs_add_le ..).trans (add_le_add (hz w) (hn Fin.elim0 z.1.2 w (t side)).1)).trans (room _ mem)
  let S := Lax641446.NamedComparison.scheme X c
  obtain ⟨hs,mass,_,_⟩ := Lax641446Proofs.NamedComparison.support X c R numeric
  have rep (g : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry g)) (hi : Integrable (fun z => g (score H.history j j z) (score H.history j (j+1) z)) μ) :=
    Lax641446Proofs.NamedComparison.raw X c g mg hi
  refine ⟨S,hs,mass.trans ?_,rep,?_,?_⟩
  · change (c:ℝ)*μ.real Set.univ=c; simp
  · intro w
    let d := fun z : WorldPair M k H.history => |score H.history j j z w-score H.history j (j+1) z w|
    have me : Measurable d := continuous_abs.measurable.comp (((measurable_pi_apply w).comp (score_m H P j j)).sub ((measurable_pi_apply w).comp (score_m H P j (j+1))))
    have good : ∀ᵐ z ∂μ, d z≤H.radius (j+1) := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=Q) (ν:=η)).ae radii.2] with z hn
      dsimp only [d,score,Pi.add_apply]
      rw [add_sub_add_left_eq_sub,abs_sub_comm]
      exact (hn Fin.elim0 z.1.2 w j).2 (by simpa only [stages.1] using valid)
    have int := Integrable.of_bound me.aestronglyMeasurable (H.radius (j+1)) (good.mono (fun z hz => by simpa only [d,Real.norm_eq_abs,abs_abs] using hz))
    rw [rep (fun X Y => |X w-Y w|) (continuous_abs.measurable.comp (((measurable_pi_apply w).comp measurable_fst).sub ((measurable_pi_apply w).comp measurable_snd))) int]
    apply mul_le_mul_of_nonneg_left _ c.coe_nonneg
    exact (integral_mono_ae int (integrable_const (H.radius (j+1))) good).trans_eq (by simp)
  · intro h mh
    let g := fun X Y : Score b => disagree (h X) (h Y)
    have mg : Measurable (Function.uncurry g) := (measurable_of_finite (Function.uncurry disagree)).comp ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd))
    have data := compare_averages Q η _ _ (mh.comp (score_m H P j j)) (mh.comp (score_m H P j (j+1)))
    rw [rep g mg data.1]
    exact mul_le_mul_of_nonneg_left data.2 c.coe_nonneg

end
end Lax641446Proofs.AdjacentNoise
