import Lax641446.PresentedForcing
import Lax641446Proofs.PresentedTrials

namespace Lax641446Proofs.PresentedForcing
open MeasureTheory Lax641446.ScorePathMenu Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.PresentedForcing
open scoped ENNReal Classical
noncomputable section
variable {b k : ℕ} {M : Tests b}

private instance freshPr (P : Sampler M k) (m : Mode M) : IsProbabilityMeasure (freshLaw P m) := by unfold freshLaw; infer_instance
instance trialPr (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : IsProbabilityMeasure (trialLaw P J α h0 h1) := by
  constructor
  rw [trialLaw,Measure.finsetSum_apply]
  have mass (c : Option (Tag M J)) : ((freshLaw P (chosen c)).map (fun y => (c,y))) Set.univ=1 := by
    have mk : Measurable (fun y : Fresh b k => (c,y)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply mk MeasurableSet.univ]
    simp
  simp only [Measure.smul_apply,smul_eq_mul,mass,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun d _ => (labels M J α h0 h1).nonnegative d),(labels M J α h0 h1).total,ENNReal.ofReal_one]

/--
---
conclusion: Lax641446.PresentedForcing.tag
---
Expand the finite mixture defining the presented trial. Its branches
have disjoint tags. Restricting the integral to one tag leaves exactly
its weight times the integral over that mode’s fresh path data.
-/
theorem tag (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (c : Option (Tag M J))
    (F : Trial M k J → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ z, if z.1 = c then F z else 0 ∂trialLaw P J α h0 h1) =
      ENNReal.ofReal ((labels M J α h0 h1).weight c) * ∫⁻ y, F (c,y) ∂freshLaw P (chosen c) := by
  let G (z : Trial M k J) := if z.1 = c then F z else 0
  have mg : Measurable G := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) mF measurable_const
  change (∫⁻ z, G z ∂_) = _
  rw [trialLaw,lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul]
  have mk (d : Option (Tag M J)) : Measurable (fun y : Fresh b k => (d,y)) := measurable_const.prodMk measurable_id
  simp_rw [lintegral_map mg (mk _)]
  rw [Finset.sum_eq_single c]
  · simp [G]
  · intro d _ ne; simp [G,ne]
  · simp

variable {X : Type} [MeasurableSpace X]

private theorem integrate_tag (P : Sampler M k) (μ : Measure X) [SFinite μ] (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (c : X → Option (Tag M J)) (mc : Measurable c) (m : Mode M) (fixed : ∀ x, chosen (c x) = m)
    (q : ℝ) (weight : ∀ x, (labels M J α h0 h1).weight (c x) = q)
    (F : X → Trial M k J → ℝ≥0∞) (mF : Measurable (Function.uncurry F)) :
    (∫⁻ z, if z.2.1 = c z.1 then F z.1 z.2 else 0 ∂μ.prod (trialLaw P J α h0 h1)) =
      ENNReal.ofReal q * ∫⁻ z, F z.1 (c z.1,z.2) ∂μ.prod (freshLaw P m) := by
  let G (z : X × Trial M k J) := if z.2.1=c z.1 then F z.1 z.2 else 0
  let H (z : X × Fresh b k) := F z.1 (c z.1,z.2)
  have mg : Measurable G := Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (mc.comp measurable_fst)) mF measurable_const
  have mh : Measurable H := mF.comp (measurable_fst.prodMk ((mc.comp measurable_fst).prodMk measurable_snd))
  change (∫⁻ z, G z ∂_) = _ * ∫⁻ z, H z ∂_
  rw [lintegral_prod G mg.aemeasurable,lintegral_prod H mh.aemeasurable]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  have h := Lax641446.PresentedForcing.tag P J α h0 h1 (c x) (F x) (mF.comp (measurable_const.prodMk measurable_id))
  rw [fixed,weight] at h
  exact h

/--
---
conclusion: Lax641446.PresentedForcing.adaptive
---
Fix the exterior, including the retained primary program and other
slots. The desired mode, descriptor and positive sign select one tag
of constant weight. Integrating the single-tag identity over the
exterior preserves its ordinary marginal and samples new path data.
-/
theorem adaptive (P : Sampler M k) (μ : Measure X) [SFinite μ] (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (m : Mode M) (σ : X → Fin J → Bool) (mσ : Measurable σ)
    (F : X → Trial M k J → ℝ≥0∞) (mF : Measurable (Function.uncurry F)) :
    (∫⁻ z, if z.2.1 = some (m,σ z.1,true) then F z.1 z.2 else 0 ∂μ.prod (trialLaw P J α h0 h1)) =
      ENNReal.ofReal (α/(2*modes M*2^J)) * ∫⁻ z, F z.1 (some (m,σ z.1,true),z.2) ∂μ.prod (freshLaw P m) := by
  apply integrate_tag P μ J α h0 h1 _ ((measurable_of_finite (fun d : Fin J → Bool => some (m,d,true))).comp mσ) m (fun _ => rfl) _ _ F mF
  intro x
  change α/(Fintype.card (Tag M J):ℝ) = _
  congr 1
  simp [Tag,Mode,modes]
  ring

/--
---
conclusion: Lax641446.PresentedForcing.shared
---
The shared tag has weight one minus the replacement rate. Under this
conditioning the primary question list and amplitude can be retained
in the exterior, with their joint marginal preserved.
-/
theorem shared (P : Sampler M k) (μ : Measure X) [SFinite μ] (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (F : X → Trial M k J → ℝ≥0∞) (mF : Measurable (Function.uncurry F)) :
    (∫⁻ z, if z.2.1 = none then F z.1 z.2 else 0 ∂μ.prod (trialLaw P J α h0 h1)) =
      ENNReal.ofReal (1-α) * ∫⁻ z, F z.1 (none,z.2) ∂μ.prod (freshLaw P (chosen (J := J) none)) :=
  integrate_tag P μ J α h0 h1 (fun _ => none) measurable_const _ (fun _ => rfl) _ (fun _ => rfl) F mF

/--
---
conclusion: Lax641446.PresentedForcing.batch
---
Separate the tested slot from the independent batch and keep its
primary variables with the other slots and the earlier history.
Exactly its trial tag and fresh path data remain to be sampled.
After forcing, reinsert the full slot at its original index before
evaluating the measurable statistic of all programs and paths.
-/
theorem batch (P : Sampler M k) (μ : Measure X) [SFinite μ] (J n : ℕ) (i : Fin (n+1))
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (m : Mode M)
    (σ : Lax641446.PresentedForcing.Exterior X M k J n → Fin J → Bool) (mσ : Measurable σ)
    (F : X × (Fin (n+1) → Sample M k J) → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ z, if (z.2 i).2.1 = some (m,σ (remaining i z),true) then F z else 0
      ∂μ.prod (Measure.pi (fun _ : Fin (n+1) => sampleLaw P J α h0 h1))) =
      ENNReal.ofReal (α/(2*modes M*2^J)) *
        ∫⁻ z, F (rebuild i z.1 (some (m,σ z.1,true),z.2)) ∂(exteriorLaw P μ J n α h0 h1).prod (freshLaw P m) := by
  let ρ := sampleLaw P J α h0 h1
  let R := (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude
  let T := trialLaw P J α h0 h1
  let ν := Measure.pi (fun _ : Fin n => ρ)
  let E := Lax641446.PresentedForcing.Exterior X M k J n
  let η := exteriorLaw P μ J n α h0 h1
  have pr : IsProbabilityMeasure ρ := (Lax641446.PresentedTrials.distribution P J α h0 h1).1
  have efin : SFinite η := by dsimp [η,exteriorLaw]; have := (Lax641446.PresentedTrials.distribution P J α h0 h1).1; infer_instance
  let split (z : X × (Fin (n+1) → Sample M k J)) : E × Trial M k J := (remaining i z,(z.2 i).2)
  have slot := (Measure.measurePreserving_swap (μ := ρ) (ν := ν)).comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) i)
  have assoc := (measurePreserving_prodAssoc μ ν ρ).symm.comp ((MeasurePreserving.id μ).prod slot)
  have pushed : MeasurePreserving split (μ.prod (Measure.pi (fun _ : Fin (n+1) => ρ))) (η.prod T) :=
    (measurePreserving_prodAssoc (μ.prod ν) R T).symm.comp assoc
  let Q (x : E) (d : Trial M k J) := F (rebuild i x d)
  have mr : Measurable (Function.uncurry (rebuild (M := M) (k := k) (J := J) (X := X) i)) := by
    apply Measurable.prodMk (measurable_fst.comp (measurable_fst.comp measurable_fst))
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Sample M k J) i).symm.measurable.comp
      (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have mq : Measurable (Function.uncurry Q) := mF.comp mr
  let test (z : E × Trial M k J) := if z.2.1=some (m,σ z.1,true) then Q z.1 z.2 else 0
  have mt : Measurable test := Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
    ((measurable_of_finite (fun d : Fin J → Bool => some (m,d,true))).comp (mσ.comp measurable_fst))) mq measurable_const
  have eq (z : X × (Fin (n+1) → Sample M k J)) : rebuild i (remaining i z) (z.2 i).2 = z := by
    change (z.1,i.insertNth (z.2 i) (i.removeNth z.2)) = z
    rw [Fin.insertNth_self_removeNth]
  have id := pushed.lintegral_comp mt
  simp only [test,split,Q,eq] at id
  exact id.trans (Lax641446.PresentedForcing.adaptive P η J α h0 h1 m σ mσ Q mq)

/--
---
conclusion: Lax641446.PresentedForcing.uniform_dominates
---
At each exterior the selected descriptor contributes one term to the
nonnegative sum over all binary descriptors. Integrate that sum and
express it as the uniform average times the number of descriptors.
-/
theorem uniform_dominates (μ : Measure X) (J : ℕ) (σ : X → Fin J → Bool)
    (F : (Fin J → Bool) → X → ℝ≥0∞) (mF : ∀ d, Measurable (F d)) :
    let n := (2:ℝ≥0∞)^J
    (∫⁻ x, F (σ x) x ∂μ) ≤ n * ((∑ d, ∫⁻ x, F d x ∂μ) / n) := by
  dsimp only
  have pos : (2:ℝ≥0∞)^J ≠ 0 := by positivity
  have top : (2:ℝ≥0∞)^J ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [mul_comm,ENNReal.div_mul_cancel pos top,←lintegral_finsetSum _ (fun d _ => mF d)]
  exact lintegral_mono fun x => Finset.single_le_sum (fun d _ => (zero_le : 0 ≤ F d x)) (Finset.mem_univ (σ x))

end
end Lax641446Proofs.PresentedForcing
