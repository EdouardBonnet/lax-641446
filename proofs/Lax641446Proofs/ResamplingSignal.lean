import Lax641446.ResamplingSignal
import Lax641446Proofs.ResamplingLaw
import Lax641446Proofs.ScoreAmplitudeBounds

namespace Lax641446Proofs.ResamplingSignal
open MeasureTheory Set Lax641446.ExteriorSelection Lax641446.ScoreNoiseSpectrum Lax641446.ScoreMarginals
open Lax641446.ScoreResampling Lax641446.EntropyRounding Lax641446.FiniteWeights
open Lax641446.ScoreCapture Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw Lax641446.RoundedScores
open Lax641446.ScoreCells Lax641446.DemandTemplate Lax641446.ResamplingTemplate Lax641446.ResamplingSignal
set_option maxHeartbeats 600000
open scoped Classical ENNReal
noncomputable section

private theorem bernoulli_pi (n : ℕ) (ρ : ℝ) (h0 : 0≤ρ) (h1 : ρ≤1) :
    (pmf (maskLaw n ρ h0 h1)).toMeasure = Measure.pi (fun _ : Fin n => (pmf (coin ρ h0 h1)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro m
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),pmf,PMF.ofFintype_apply,maskLaw,Lax641446.PrefixLaws.sampled]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (coin ρ h0 h1).nonnegative (m i))

private theorem relabel {n N : ℕ} (a : Fin n ≃ Fin N) (ν : Measure Bool) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun m : Fin N → Bool => fun i => m (a i))
      (Measure.pi (fun _ : Fin N => ν)) (Measure.pi (fun _ : Fin n => ν)) := by
  have mm : Measurable (fun m : Fin N → Bool => fun i => m (a i)) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  refine ⟨mm,(Measure.pi_eq fun E mE => ?_).symm⟩
  rw [Measure.map_apply mm (MeasurableSet.univ_pi mE)]
  have eq : (fun m : Fin N → Bool => fun i => m (a i)) ⁻¹' univ.pi E = univ.pi (fun j => E (a.symm j)) := by
    ext m
    simp only [mem_preimage,mem_univ_pi]
    constructor
    · intro all j; simpa only [Equiv.apply_symm_apply] using all (a.symm j)
    · intro all i; simpa only [Equiv.symm_apply_apply] using all (a i)
  rw [eq,Measure.pi_pi]
  exact a.symm.prod_comp (fun i => ν (E i))

private theorem boundedIntegral {X : Type} [MeasurableSpace X] (H : X → Bool × Bool) (m : Measurable H) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun z => disagree (H z).1 (H z).2) μ := by
  have hd : Measurable (Function.uncurry disagree) := measurable_of_finite _
  apply Integrable.of_bound (hd.comp m).aestronglyMeasurable 1
  filter_upwards with z
  change ‖disagree (H z).1 (H z).2‖ ≤ 1
  unfold disagree
  split <;> norm_num

/--
---
conclusion: Lax641446.ResamplingSignal.mask_distance
---
Sample the mask and two independent vectors first. Pair their coordinates
and choose both entries of each refreshed slot with its one mask bit.
Each selected pair has the refresh measure. Fubini and the finite mask
law give the conditional disagreement on the right.
-/
theorem mask_distance {n N : ℕ} {Y : Type} [MeasurableSpace Y] (a : Fin n ≃ Fin N) (μ : Measure Y) [IsProbabilityMeasure μ]
    (ρ : ℝ) (h0 : 0≤ρ) (h1 : ρ≤1) (H : (Fin n → Y) → Bool) (mH : Measurable H) :
    (∫ z, disagree (H (fun i => (z i).1)) (H (fun i => (z i).2)) ∂Measure.pi (fun _ : Fin n => refresh μ ρ)) =
      mean (maskLaw N ρ h0 h1) (fun m => ∫ x, ∫ y, disagree (H x) (H (spliceSlots a m x y))
        ∂Measure.pi (fun _ : Fin n => μ) ∂Measure.pi (fun _ : Fin n => μ)) := by
  let B := (pmf (coin ρ h0 h1)).toMeasure
  let P := Measure.pi (fun _ : Fin n => μ)
  let Q := (pmf (maskLaw N ρ h0 h1)).toMeasure
  let pick (z : Bool × Y × Y) := (z.2.1,if z.1=false then z.2.2 else z.2.1)
  let data (z : (Fin N → Bool) × (Fin n → Y) × (Fin n → Y)) := fun i => pick (z.1 (a i),z.2.1 i,z.2.2 i)
  let obs (z : Fin n → Y × Y) := disagree (H (fun i => (z i).1)) (H (fun i => (z i).2))
  have prob : IsProbabilityMeasure (refresh μ ρ) := (Lax641446Proofs.ScoreResampling.marginals μ ρ h0 h1).1
  have hb : B {false}=ENNReal.ofReal ρ := by unfold B; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; rfl
  have selected := Lax641446Proofs.ResamplingLaw.select_pair B μ false ρ h0 hb
  have joint : MeasurePreserving data (Q.prod (P.prod P)) (Measure.pi (fun _ : Fin n => refresh μ ρ)) := by
    have mask : MeasurePreserving (fun m : Fin N → Bool => fun i => m (a i)) Q (Measure.pi fun _ : Fin n => B) := by
      change MeasurePreserving _ (pmf (maskLaw N ρ h0 h1)).toMeasure _; rw [bernoulli_pi]; exact relabel a B
    have xy := Lax641446Proofs.ResamplingLaw.product (fun _ : Fin n => μ) (fun _ => μ)
    have packs := Lax641446Proofs.ResamplingLaw.product (fun _ : Fin n => B) (fun _ => μ.prod μ)
    exact (measurePreserving_pi _ _ (fun _ : Fin n => selected)).comp (packs.comp (mask.prod xy))
  have left : Measurable (fun z : Fin n → Y × Y => H (fun i => (z i).1)) :=
    mH.comp (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i))
  have right : Measurable (fun z : Fin n → Y × Y => H (fun i => (z i).2)) :=
    mH.comp (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
  have mob : Measurable obs := (measurable_of_finite (Function.uncurry disagree)).comp (left.prodMk right)
  have rows (u) : Measurable (fun z : (Fin n → Y) × (Fin n → Y) => data (u,z)) := joint.measurable.comp (measurable_const.prodMk measurable_id)
  have integrable : Integrable (fun z => obs (data z)) (Q.prod (P.prod P)) := boundedIntegral _ ((left.prodMk right).comp joint.measurable) (Q.prod (P.prod P))
  have each (m : Fin N → Bool) : Integrable (fun z => obs (data (m,z))) (P.prod P) := boundedIntegral _ ((left.prodMk right).comp (rows m)) (P.prod P)
  change (∫ z, obs z ∂_) = _
  rw [←joint.map_eq,integral_map joint.measurable.aemeasurable mob.aestronglyMeasurable,integral_prod _ integrable]
  simp_rw [integral_prod _ (each _)]
  change (∫ m, _ ∂(pmf (maskLaw N ρ h0 h1)).toMeasure) = _
  rw [Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  apply congrArg (mean (maskLaw N ρ h0 h1))
  funext m
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  change disagree (H x) (H (fun i => if m (a i)=false then y i else x i)) = disagree (H x) (H (spliceSlots a m x y))
  congr 2
  funext i
  cases v : m (a i) <;> simp [spliceSlots,v]

private theorem ungroup_law {b n m : ℕ} {h : Fin m → ℕ} (P : Law (Predicate b)) (e : Slot h ≃ Fin n) :
    MeasurePreserving (ungroup (b:=b) e) (Measure.pi (fun _ : Fin n => (pmf P).toMeasure.prod amplitude))
      (Measure.pi (entry P)) := by
  have mu : Measurable (ungroup (b:=b) e) := by
    apply measurable_pi_lambda
    rintro ⟨i,bit⟩
    cases bit
    · exact measurable_fst.comp (measurable_pi_apply _)
    · exact measurable_snd.comp (measurable_pi_apply _)
  have pairs := Lax641446Proofs.ResamplingLaw.product (fun _ : Fin n => (pmf P).toMeasure) (fun _ => amplitude)
  have both := Lax641446Proofs.PrimaryScoreCoordinates.pack_law P e
  refine ⟨mu,?_⟩
  rw [←pairs.map_eq,Measure.map_map mu pairs.measurable]
  have eq : ungroup (b:=b) e ∘ Lax641446.ResamplingLaw.pairCoordinates = Lax641446Proofs.PrimaryScoreCoordinates.pack e := by
    funext z ⟨i,bit⟩; cases bit <;> rfl
  rw [eq]; exact both.map_eq

private theorem binary (u v : Bool) : disagree u v = (indicator u-indicator v)^2 := by cases u <;> cases v <;> norm_num [disagree,Lax641446.FiniteWeights.indicator]

private theorem splice_ungroup {b n m : ℕ} {h : Fin m → ℕ} (e : Slot h ≃ Fin n)
    (mask : Fin (Fintype.card (Slot h)) → Bool) (x y : Fin n → Predicate b × ℝ) :
    ungroup e (spliceSlots (e.symm.trans (Fintype.equivFin (Slot h))) mask x y) =
      splice (retained (slotNumber h) mask) (ungroup e x) (ungroup e y) := by
  funext ⟨i,bit⟩
  have mem : (i,bit)∈retained (slotNumber h) mask ↔ mask (Fintype.equivFin (Slot h) i)=true :=
    ⟨fun hi => (Finset.mem_filter.mp hi).2,fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  simp only [splice,mem]
  cases bit <;> cases hm : mask (Fintype.equivFin (Slot h) i) <;> simp [spliceSlots,ungroup,hm]

private theorem transport {U V : Type} [MeasurableSpace U] [MeasurableSpace V] {μ : Measure U}
    {η : Measure V} [IsProbabilityMeasure η] {q : U → V} (law : MeasurePreserving q μ η)
    (g : U → U → ℝ) (K : V → V → ℝ) (mk : Measurable (Function.uncurry K))
    (point : ∀ x y, g x y=K (q x) (q y)) :
    (∫ x, ∫ y, g x y ∂μ ∂μ) = ∫ x, ∫ y, K x y ∂η ∂η := by
  have inner (x : U) : (∫ y, g x y ∂μ) = ∫ y, K (q x) y ∂η := by
    have eq : g x=fun y => K (q x) (q y) := funext (point x)
    rw [eq]
    exact Lax641446Proofs.PrimaryPresentations.pushed law (K (q x)) (mk.comp (measurable_const.prodMk measurable_id))
  rw [show (fun x => ∫ y, g x y ∂μ) = (fun x => ∫ y, K (q x) y ∂η) from funext inner]
  exact Lax641446Proofs.PrimaryPresentations.pushed law (fun x => ∫ y, K x y ∂η)
    mk.stronglyMeasurable.integral_prod_right'.measurable

/--
---
conclusion: Lax641446.ResamplingSignal.lookup
---
Unpack each complete slot into its independent presentation and amplitude
coordinates. The same mask retains both, and splicing the two complete
vectors commutes with unpacking. For a Boolean lookup the squared
difference equals the disagreement indicator.
-/
theorem lookup {b k d q r m : ℕ} {h : Fin m → ℕ} (C : Lax641446.ScoreKeys.Coding b q) (ss : List ℝ)
    (hr : 0<r) (hd : 0<d) (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ)
    (e : Slot h ≃ Fin ss.length) (H : Score b → Bool) (mH : Measurable H) :
    let P := predicateLaw hd draw
    let ρ := 1/(r:ℝ)
    let f := fun x => indicator (H (Lax641446.PrimaryScoreCoordinates.score ss e x))
    (scheme C ss hr hd draw fit W).raw (fun X Y => disagree (H X) (H Y)) =
      W*noise (entry P) (slotNumber h) ρ (by dsimp [ρ]; positivity)
        (by exact (div_le_one (by positivity)).mpr (by exact_mod_cast hr)) f := by
  let P := predicateLaw hd draw
  let ρ := 1/(r:ℝ)
  have h0 : 0≤ρ := by dsimp [ρ]; positivity
  have h1 : ρ≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
  let μ := (pmf P).toMeasure.prod amplitude
  let V := Measure.pi (fun _ : Fin ss.length => μ)
  let η := Measure.pi (entry (h:=h) P)
  let U := scheme C ss hr hd draw fit W
  let f := fun x => indicator (H (Lax641446.PrimaryScoreCoordinates.score ss e x))
  let hRaw := fun x => H (Lax641446.PrimaryScoreCoordinates.score ss e x)
  let J := fun x => hRaw (ungroup e x)
  let a := e.symm.trans (Fintype.equivFin (Slot h))
  have law := ungroup_law P e
  have mY : Measurable hRaw := mH.comp (Lax641446Proofs.PrimaryScoreCoordinates.score_m ss e)
  have mJ : Measurable J := mY.comp law.measurable
  have mf : Measurable f := (measurable_of_finite indicator).comp mY
  have pr : IsProbabilityMeasure (refresh μ ρ) := (Lax641446Proofs.ScoreResampling.marginals μ ρ h0 h1).1
  have assess (side : Bool) (z : Fin ss.length → (Predicate b × ℝ) × (Predicate b × ℝ)) :
      Lax641446.ResamplingLaw.pairScore ss side z =
        Lax641446.PrimaryScoreCoordinates.score ss e (ungroup e (fun i => if side then (z i).2 else (z i).1)) := by
    funext w
    simp only [Lax641446.ResamplingLaw.pairScore,Lax641446.PrimaryScoreCoordinates.score,addSlots,Pi.zero_apply,zero_add,
      ungroup,Equiv.apply_symm_apply,atTruth]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let D (z : Fin ss.length → (Predicate b × ℝ) × (Predicate b × ℝ)) := disagree (J (fun i => (z i).1)) (J (fun i => (z i).2))
  have dc (z) : disagree (H (Lax641446.ResamplingLaw.pairScore ss false z)) (H (Lax641446.ResamplingLaw.pairScore ss true z))=D z := by rw [assess,assess]; rfl
  have int : Integrable D (Measure.pi (fun _ : Fin ss.length => refresh μ ρ)) := boundedIntegral _
    ((mJ.comp (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i))).prodMk
      (mJ.comp (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)))) _
  have mb : Measurable (Function.uncurry (fun X Y : Score b => disagree (H X) (H Y))) :=
    (measurable_of_finite (Function.uncurry disagree)).comp ((mH.comp measurable_fst).prodMk (mH.comp measurable_snd))
  have compiled := Lax641446Proofs.ResamplingLaw.comparison C ss hr hd draw fit W _ mb
  dsimp only at compiled
  simp only [dc] at compiled
  change U.raw _ = W*noise (entry P) (slotNumber h) ρ h0 h1 f
  rw [compiled int]
  apply congrArg ((W:ℝ) * ·)
  rw [show (∫ z, D z ∂Measure.pi (fun _ : Fin ss.length => refresh μ ρ)) = _ from mask_distance a μ ρ h0 h1 J mJ]
  unfold noise
  apply congrArg (mean (maskLaw _ ρ h0 h1))
  funext mask
  let S := retained (slotNumber h) mask
  let K (x y : Sample b h) := (f x-f (splice S x y))^2
  have mk : Measurable (Function.uncurry K) := ((mf.comp measurable_fst).sub (mf.comp (Lax641446Proofs.ScoreMarginals.measurable_splice S))).pow_const _
  apply transport law (fun x y => disagree (J x) (J (spliceSlots a mask x y))) K mk
  intro x y
  change disagree (hRaw (ungroup e x)) (hRaw (ungroup e (spliceSlots a mask x y))) =
    (indicator (hRaw (ungroup e x))-indicator (hRaw (splice S (ungroup e x) (ungroup e y))))^2
  rw [binary,splice_ungroup]

end
end Lax641446Proofs.ResamplingSignal
