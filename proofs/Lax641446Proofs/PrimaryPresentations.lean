import Lax641446.PrimaryPresentations
import Lax641446Proofs.ScoreAmplitudeBounds

namespace Lax641446Proofs.PrimaryPresentations
open MeasureTheory
open Lax641446.ScoreMarginals Lax641446.ScoreNoiseSpectrum Lax641446.ScoreCapture
open Lax641446.ScoreAmplitudeBounds Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw
open Lax641446.EntropyRounding Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.ScoreFreezing
open Lax641446.RoundedScores Lax641446.FiniteWeights Lax641446.PrimaryPresentations
open Lax641446Proofs.ScoreErasureProduct Lax641446Proofs.ScoreMarginals
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

omit [Fintype ι] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)] in
private theorem splice_map (q : (i : ι) → X i → Y i) (S : Finset ι) (x y : (i : ι) → X i) :
    applyEach q (splice S x y) = splice S (applyEach q x) (applyEach q y) := by
  funext i
  by_cases hi : i ∈ S <;> simp [splice,applyEach,hi]

private theorem pushed {U V : Type} [MeasurableSpace U] [MeasurableSpace V] {μ : Measure U} {η : Measure V}
    {q : U → V} (law : MeasurePreserving q μ η) (f : V → ℝ) (mf : Measurable f) :
    (∫ x, f (q x) ∂μ) = ∫ y, f y ∂η := by
  rw [← law.map_eq,integral_map law.measurable.aemeasurable mf.aestronglyMeasurable]

/--
---
conclusion: Lax641446.PrimaryPresentations.reveal_map
---
Splicing commutes with reading a presentation separately in each
coordinate. Pushing the independent unrevealed coordinates through
their reading maps therefore gives exactly the predicate projection.
-/
theorem reveal_map (μ : (i : ι) → Measure (X i)) (η : (i : ι) → Measure (Y i))
    [∀ i, IsProbabilityMeasure (η i)] (q : (i : ι) → X i → Y i) (hq : ∀ i, MeasurePreserving (q i) (μ i) (η i))
    (S : Finset ι) (f : ((i : ι) → Y i) → ℝ) (mf : Measurable f) (x : (i : ι) → X i) :
    reveal μ S (fun y => f (applyEach q y)) x = reveal η S f (applyEach q x) := by
  simp only [reveal,splice_map]
  have law : MeasurePreserving (applyEach q) (Measure.pi μ) (Measure.pi η) := measurePreserving_pi μ η hq
  exact pushed law (fun z => f (splice S (applyEach q x) z))
    (mf.comp ((measurable_splice S).comp (measurable_const.prodMk measurable_id)))

private theorem noise_map (μ : (i : ι) → Measure (X i)) (η : (i : ι) → Measure (Y i))
    [∀ i, IsProbabilityMeasure (η i)] (q : (i : ι) → X i → Y i) (hq : ∀ i, MeasurePreserving (q i) (μ i) (η i))
    {n : ℕ} (slots : ι → Fin n) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (f : ((i : ι) → Y i) → ℝ) (mf : Measurable f) :
    noise μ slots ρ h0 h1 (fun y => f (applyEach q y)) = noise η slots ρ h0 h1 f := by
  have law : MeasurePreserving (applyEach q) (Measure.pi μ) (Measure.pi η) := measurePreserving_pi μ η hq
  apply congrArg (mean _)
  funext mask
  let S := retained slots mask
  let G (z : ((i : ι) → Y i) × ((i : ι) → Y i)) := (f z.1-f (splice S z.1 z.2))^2
  have mG : Measurable G := ((mf.comp measurable_fst).sub (mf.comp (measurable_splice S))).pow_const _
  have row (x) : (∫ y, G (applyEach q x,applyEach q y) ∂Measure.pi μ) =
      ∫ y, G (applyEach q x,y) ∂Measure.pi η := pushed law _ (mG.comp (measurable_const.prodMk measurable_id))
  simp only [splice_map]
  change (∫ x, ∫ y, G (applyEach q x,applyEach q y) ∂Measure.pi μ ∂Measure.pi μ) = _
  simp only [row]
  exact pushed law _ mG.stronglyMeasurable.integral_prod_right'.measurable

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {b M : ℕ} {h : Fin M → ℕ}

theorem pmf_map {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] (P : Law A) (r : A → V) :
    MeasurePreserving r (pmf P).toMeasure (pmf (mapLaw P r)).toMeasure := by
  have mr : Measurable r := measurable_of_finite _
  refine ⟨mr,?_⟩
  rw [PMF.toMeasure_map _ _ mr]
  apply congrArg PMF.toMeasure
  ext v
  rw [PMF.map_apply,tsum_fintype]
  simp only [pmf,PMF.ofFintype_apply,mapLaw]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> first | exact P.nonnegative i | exact le_rfl)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : r i = v
  · simp [hi]
  · simp [hi,Ne.symm hi]

private theorem laws (P : Law A) (r : A → Predicate b) (c : Coord h) :
    MeasurePreserving (read r c) (raw P c) (entry (mapLaw P r) c) := by
  obtain ⟨i,d⟩ := c
  cases d
  · exact pmf_map P r
  · exact MeasurePreserving.id amplitude

/--
---
conclusion: Lax641446.PrimaryPresentations.labelled
---
Push the presentation product through the predicate maps for the noise
and demand averages. The conditional projections still condition on the
full labelled data. Their squared norms give the same captured signal,
and the direct conditional variance bounds apply on the labelled space.
-/
theorem labelled (P : Law A) (r : A → Predicate b) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (H : Score b → Bool) (mH : Measurable H) (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ) :
    let μ := raw (h := h) P
    let f := fun x => indicator (H (score ss e (applyEach (read r) x)))
    let m := ∫ Y, indicator (H Y) ∂demand (mapLaw P r) ss
    let ν := m*(1-m)
    noise μ (slotNumber h) ρ h0 h1 f ≤ ν/16 →
      (mean (freezeLaw h) (fun u => ∫ x, localEnergy μ (frozen u) f x ∂Measure.pi μ) ≤ ν) ∧
      (∀ F x, localEnergy μ F f x ≤ 1/4) ∧
      (1/4:ℝ)^(k+2)*ν ≤ mean (freezeLaw h) (fun u => ∑ i : Slot h,
        ∫ x, (reveal μ (both (frozen u) i) (basic μ (frozen u) i f) x)^2 ∂Measure.pi μ) := by
  let μ := raw (h := h) P
  let η := entry (h := h) (mapLaw P r)
  let q := read (h := h) r
  have lp c : IsProbabilityMeasure (μ c) := by obtain ⟨i,d⟩ := c; cases d
                                               · exact inferInstanceAs (IsProbabilityMeasure (pmf P).toMeasure)
                                               · exact Lax641446Proofs.PrimaryScoreLaw.amplitude_probability
  have law : MeasurePreserving (applyEach q) (Measure.pi μ) (Measure.pi η) := measurePreserving_pi μ η (laws P r)
  let J := fun x : Sample b h => H (score ss e x)
  let f := fun x => indicator (J x)
  have mJ : Measurable J := mH.comp (Lax641446Proofs.PrimaryScoreCoordinates.score_m ss e)
  have mf : Measurable f := (measurable_of_finite indicator).comp mJ
  have cap x : |f x| ≤ 1 := by cases v : J x <;> simp [f,v,indicator]
  have reg : Regular f := ⟨mf,1,cap⟩
  let m := ∫ Y, indicator (H Y) ∂demand (mapLaw P r) ss
  change noise μ (slotNumber h) ρ h0 h1 (fun y => f (applyEach q y)) ≤ (m*(1-m))/16 → _
  rw [noise_map μ η q (laws P r) _ _ _ _ f mf]
  intro raw_bound
  have center : (∫ y, f (applyEach q y) ∂Measure.pi μ) = m :=
    (pushed law f mf).trans (Lax641446Proofs.PrimaryScoreCoordinates.demand_law (mapLaw P r) ss e _ ((measurable_of_finite indicator).comp mH)
      1 (fun y => by cases hy : H y <;> simp [hy,indicator]))
  have upper := Lax641446Proofs.ScoreAmplitudeBounds.average μ (fun y => J (applyEach q y)) (mJ.comp law.measurable)
  dsimp only at upper
  rw [show (∫ y, indicator (J (applyEach q y)) ∂Measure.pi μ) = m from center] at upper
  refine ⟨upper,fun F x => Lax641446Proofs.ScoreAmplitudeBounds.conditional μ F _ (mJ.comp law.measurable) x,?_⟩
  have lower := Lax641446Proofs.PrimaryScoreCoordinates.amplitude_signal (mapLaw P r) ss e H mH k room ρ h0 h1 large raw_bound
  let pulled := fun y => f (applyEach q y)
  have pr : Measurable pulled := mf.comp law.measurable
  have per (F : Finset (Slot h)) (i : Slot h) : (∫ x, (reveal μ (both F i) (basic μ F i pulled) x)^2 ∂Measure.pi μ) =
      ∫ y, (reveal η (both F i) f y-reveal η (present F i) f y)^2 ∂Measure.pi η := by
    simp only [Lax641446Proofs.ScoreAmplitudeBounds.tower μ F i pulled pr 1 (fun y => cap (applyEach q y)),pulled,
      reveal_map μ η q (laws P r) _ f mf]
    exact pushed law _ ((regular_reveal η _ reg).sub (regular_reveal η _ reg)).sq.1
  change _ ≤ mean (freezeLaw h) (fun u => ∑ i : Slot h, ∫ x, (reveal μ (both (frozen u) i) (basic μ (frozen u) i pulled) x)^2 ∂Measure.pi μ)
  simp only [per]
  exact lower

end
end Lax641446Proofs.PrimaryPresentations
