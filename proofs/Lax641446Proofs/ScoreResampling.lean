import Lax641446.ScoreResampling
import Lax641446Proofs.PrimaryScoreLaw
import Lax641446Proofs.DemandSlots
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreResampling
open MeasureTheory ProbabilityTheory Lax641446.ScoreResampling Set
noncomputable section

/--
---
conclusion: Lax641446.ScoreResampling.marginals
---
The diagonal and independent couplings both have the original
marginals. Their positive mixture has total mass 1.
-/
theorem marginals {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : IsProbabilityMeasure (refresh μ ρ) ∧
    MeasurePreserving Prod.fst (refresh μ ρ) μ ∧ MeasurePreserving Prod.snd (refresh μ ρ) μ := by
  have md : Measurable (fun x : Ω => (x,x)) := measurable_id.prodMk measurable_id
  have mass : ENNReal.ofReal (1-ρ)+ENNReal.ofReal ρ = 1 := by
    rw [←ENNReal.ofReal_add (by linarith) h0]
    simp
  have weights : ENNReal.ofReal (1-ρ) • μ + ENNReal.ofReal ρ • μ = μ := by rw [←add_smul,mass,one_smul]
  have prob := Measure.isProbabilityMeasure_map (μ := μ) md.aemeasurable
  constructor
  · constructor
    simp [refresh,Measure.add_apply,Measure.smul_apply,smul_eq_mul,mass]
  constructor
  · refine ⟨measurable_fst,?_⟩
    rw [refresh, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      Measure.map_map measurable_fst md,Measure.map_fst_prod,measure_univ,one_smul]
    change ENNReal.ofReal (1-ρ) • μ.map id + ENNReal.ofReal ρ • μ = μ
    rwa [Measure.map_id]
  · refine ⟨measurable_snd,?_⟩
    rw [refresh, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
      Measure.map_map measurable_snd md,Measure.map_snd_prod,measure_univ,one_smul]
    change ENNReal.ofReal (1-ρ) • μ.map id + ENNReal.ofReal ρ • μ = μ
    rwa [Measure.map_id]

private theorem pushed_mean {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} {Q : Measure A} {g : Ω → A} (h : MeasurePreserving g P Q)
    (f : A → ℝ) (mf : Measurable f) : (∫ x, f (g x) ∂P) = ∫ y, f y ∂Q := by
  simpa only [h.map_eq] using
    (integral_map (μ := P) (f := f) h.measurable.aemeasurable mf.aestronglyMeasurable).symm

private theorem slot {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    let d := fun z : Ω × Ω => f z.1-f z.2
    MemLp d 2 (refresh μ ρ) ∧ (∫ z, d z ∂refresh μ ρ) = 0 ∧
      variance d (refresh μ ρ) = 2*ρ*variance f μ := by
  let d := fun z : Ω × Ω => f z.1-f z.2
  change MemLp d 2 _ ∧ _ = 0 ∧ variance d _ = _
  have md : Measurable d := (mf.comp measurable_fst).sub (mf.comp measurable_snd)
  obtain ⟨prob,l,r⟩ := Lax641446.ScoreResampling.marginals μ ρ h0 h1
  have moments (Q : Measure (Ω × Ω)) [IsProbabilityMeasure Q]
      (l : MeasurePreserving Prod.fst Q μ) (r : MeasurePreserving Prod.snd Q μ) :
      MemLp d 2 Q ∧ (∫ z, d z ∂Q) = 0 := by
    have a := hf.comp_measurePreserving l
    have b := hf.comp_measurePreserving r
    refine ⟨a.sub b,?_⟩
    rw [show (∫ z, d z ∂Q) = (∫ z, f z.1 ∂Q) - ∫ z, f z.2 ∂Q from
      integral_sub (a.integrable one_le_two) (b.integrable one_le_two),pushed_mean l f mf,pushed_mean r f mf,sub_self]
  obtain ⟨hr,zr⟩ := moments _ l r
  obtain ⟨hi,zi⟩ := moments (μ.prod μ) measurePreserving_fst measurePreserving_snd
  have mdg : Measurable (fun x : Ω => (x,x)) := measurable_id.prodMk measurable_id
  have msq : Measurable (fun z => (d z)^2) := md.pow_const _
  have diag0 : (fun z => (d z)^2) ∘ (fun x : Ω => (x,x)) = (fun _ => 0) := by funext x; simp [d]
  have hd : Integrable (fun z => (d z)^2) (μ.map (fun x => (x,x))) := by
    rw [integrable_map_measure msq.aestronglyMeasurable mdg.aemeasurable,diag0]
    exact integrable_zero _ _ _
  have dz : (∫ z, (d z)^2 ∂μ.map (fun x => (x,x))) = 0 := by
    rw [integral_map mdg.aemeasurable msq.aestronglyMeasurable]
    simp [d]
  have ind : (∫ z, (d z)^2 ∂μ.prod μ) = 2*variance f μ := by
    have v := variance_add_prod hf hf.neg
    change variance (fun z : Ω × Ω => f z.1 + -f z.2) (μ.prod μ) = _ at v
    have vs : variance d (μ.prod μ) = 2*variance f μ := by
      simpa [d, sub_eq_add_neg,variance_neg,two_mul] using v
    simpa only [variance_eq_integral md.aemeasurable,zi,sub_zero] using vs
  refine ⟨hr,zr,?_⟩
  rw [variance_eq_integral md.aemeasurable,zr]
  simp only [sub_zero]
  rw [refresh,integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top)
    (hi.integrable_sq.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,dz,ind,
    ENNReal.toReal_ofReal h0]
  simp only [smul_eq_mul]
  ring

private theorem sum_moments {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) (mf : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    let law := Measure.pi (fun i => refresh (μ i) ρ)
    MemLp (difference f) 2 law ∧ (∫ z, difference f z ∂law) = 0 ∧
      variance (difference f) law = 2*ρ*∑ i, variance (f i) (μ i) := by
  let Q := fun i => refresh (μ i) ρ
  have prob (i) : IsProbabilityMeasure (Q i) := (Lax641446.ScoreResampling.marginals (μ i) ρ h0 h1).1
  let d := fun i (z : Ω i × Ω i) => f i z.1-f i z.2
  have part := fun i => slot (μ i) (f i) (mf i) (hf i) ρ h0 h1
  have lp i : MemLp (d i) 2 (Q i) := (part i).1
  have pull i := (lp i).comp_measurePreserving (measurePreserving_eval Q i)
  have sum := memLp_finsetSum Finset.univ fun i _ => pull i
  refine ⟨sum,?_,?_⟩
  · change (∫ z, ∑ i, d i (z i) ∂Measure.pi Q) = 0
    rw [integral_finsetSum (μ := Measure.pi Q) (f := fun i (z : (j : Fin n) → Ω j × Ω j) => d i (z i)) Finset.univ (fun i _ => (pull i).integrable one_le_two)]
    apply Finset.sum_eq_zero
    intro i _
    have md : Measurable (d i) := ((mf i).comp measurable_fst).sub ((mf i).comp measurable_snd)
    exact (pushed_mean (measurePreserving_eval Q i) (d i) md).trans (part i).2.1
  · have eq : difference f = ∑ i, fun z => d i (z i) := by funext z; simp [difference,d,Finset.sum_apply]
    rw [eq,variance_sum_pi lp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (part i).2.2

/--
---
conclusion: Lax641446.ScoreResampling.moment
---
All slot differences are centered. Their variances add on the product
space, with the independent redraw contributing twice the slot
variance and the diagonal branch contributing zero.
-/
theorem moment {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) (mf : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (∫ z, (difference f z)^2 ∂Measure.pi (fun i => refresh (μ i) ρ)) = 2*ρ*∑ i, variance (f i) (μ i) := by
  obtain ⟨h,z,v⟩ := sum_moments μ f mf hf ρ h0 h1
  simpa only [variance_eq_integral h.aemeasurable,z,sub_zero] using v

/--
---
conclusion: Lax641446.ScoreResampling.cost
---
The variance of the absolute difference is nonnegative, so its mean
squared is bounded by its second moment. At the stated refresh rate
the squared weighted truth cost is at most $1/6$.
-/
theorem cost {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : Fin n) → Ω i → ℝ) (mf : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (T : ℝ) (ht : 1 ≤ T) (total : ∑ i, variance (f i) (μ i) ≤ 2/3) :
    16*T*(∫ z, |difference f z| ∂Measure.pi (fun i => refresh (μ i) (1/(2048*T^2)))) < 1 := by
  let ρ := 1/(2048*T^2)
  have tp : 0<T := by linarith
  have h0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have h1 : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (T-1)]
  let Q := fun i => refresh (μ i) ρ
  have prob (i) : IsProbabilityMeasure (Q i) := (Lax641446.ScoreResampling.marginals (μ i) ρ h0 h1).1
  have lp := (sum_moments μ f mf hf ρ h0 h1).1
  let D := difference f
  let E := ∫ z, |D z| ∂Measure.pi Q
  have jensen : E^2 ≤ ∫ z, (D z)^2 ∂Measure.pi Q := by
    have v := variance_nonneg (fun z => |D z|) (Measure.pi Q)
    have la : MemLp (fun z => |D z|) 2 (Measure.pi Q) := lp.norm
    rw [variance_eq_sub la] at v
    simpa only [Pi.pow_apply,sq_abs] using sub_nonneg.mp v
  have eq := Lax641446.ScoreResampling.moment μ f mf hf ρ h0 h1
  have bound : E^2 ≤ 2*ρ*(2/3) := jensen.trans (eq.le.trans (mul_le_mul_of_nonneg_left total (by positivity)))
  have scaled := mul_le_mul_of_nonneg_left bound (sq_nonneg (16*T))
  have cancel : (16*T)^2*(2*ρ*(2/3)) = 1/6 := by dsimp [ρ]; field_simp; ring
  rw [cancel] at scaled
  change 16*T*E < 1
  nlinarith only [scaled,sq_nonneg (16*T*E-1)]

open Lax641446.ExteriorSelection Lax641446.DemandSlots Lax641446.RoundedScores Lax641446.PrimaryScoreLaw
open Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446Proofs.PrimaryScoreLaw

private theorem primary_slot {b : ℕ} (P : Law (Predicate b)) (w : Assignment b) (s : ℝ) :
    let μ := (pmf P).toMeasure.prod amplitude
    Measurable (atTruth w s) ∧ MemLp (atTruth w s) 2 μ ∧
      ProbabilityTheory.variance (atTruth w s) μ = mean P (fun r => indicator (r w))*s^2/6 := by
  let μ := (pmf P).toMeasure.prod amplitude
  let g (r : Predicate b) := Lax641446.FiniteWeights.indicator (r w)
  have mg : Measurable g := (measurable_of_finite Lax641446.FiniteWeights.indicator).comp (measurable_pi_apply w)
  have mf : Measurable (atTruth w s) := (measurable_const.mul (mg.comp measurable_fst)).mul measurable_snd
  have lp : MemLp (atTruth w s) 2 μ := by
    apply MemLp.of_bound mf.aestronglyMeasurable |s|
    have bounded : ∀ᵐ z ∂μ, |z.2| ≤ 1 := Measure.quasiMeasurePreserving_snd.ae amplitude_support
    filter_upwards [bounded] with z hz
    change |s * Lax641446.FiniteWeights.indicator (z.1 w) * z.2| ≤ |s|
    cases z.1 w <;> simp [Lax641446.FiniteWeights.indicator,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg s) hz
  have am0 : (∫ a, a ∂amplitude) = 0 := by
    rw [amplitude_integral (fun a => a) (continuous_id.intervalIntegrable ..).1, integral_id]
    norm_num
  have am2 : (∫ a, a^2 ∂amplitude) = 1/6 := by
    rw [amplitude_integral (fun a => a^2) ((continuous_id.pow 2).intervalIntegrable ..).1, integral_pow]
    norm_num
  have center : (∫ z, atTruth w s z ∂μ) = 0 := by
    change (∫ z, (s*g z.1)*z.2 ∂(pmf P).toMeasure.prod amplitude) = 0
    rw [integral_prod_mul (fun r => s*g r) (fun a => a),am0,mul_zero]
  refine ⟨mf,lp,?_⟩
  rw [variance_eq_integral mf.aemeasurable,center]
  simp only [sub_zero]
  calc
    _ = ∫ z, (s^2*g z.1)*z.2^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      dsimp [atTruth,g]
      cases z.1 w <;> simp [Lax641446.FiniteWeights.indicator,mul_pow]
    _ = _ := by
      rw [integral_prod_mul (fun r => s^2*g r) (fun a : ℝ => a^2),am2, integral_const_mul,pmf_average]
      ring

theorem truth_integrable {b : ℕ} (P : Law (Predicate b)) (w : Assignment b) (ss : List ℝ)
    (ρ : ℝ) (h0 : 0≤ρ) (h1 : ρ≤1) :
    let μ := (pmf P).toMeasure.prod amplitude
    Integrable (fun z => |difference (fun i : Fin ss.length => atTruth w (ss.get i)) z|) (Measure.pi (fun _ : Fin ss.length => refresh μ ρ)) := by
  let μ := (pmf P).toMeasure.prod amplitude
  have each (i : Fin ss.length) := primary_slot P w (ss.get i)
  have pr : IsProbabilityMeasure (refresh μ ρ) := (Lax641446.ScoreResampling.marginals μ ρ h0 h1).1
  exact ((sum_moments (fun _ : Fin ss.length => μ) _ (fun i => (each i).1) (fun i => (each i).2.1) ρ h0 h1).1.integrable one_le_two).abs

/--
---
conclusion: Lax641446.ScoreResampling.truth
---
For the actual predicate and half-erased amplitude, the evaluated
slot is centered and its variance is $p s^2/6$. Admissibility bounds
the sum by $2/3$, establishing the resampling budget at the witness.
-/
theorem truth {b : ℕ} (P : Law (Predicate b)) (w : Assignment b) (stages : List Stage)
    (ok : Admissible (mean P (fun r => indicator (r w))) stages) (T : ℝ) (ht : 1 ≤ T) :
    let ss := scales stages
    let μ := (pmf P).toMeasure.prod amplitude
    16*T*(∫ z, |difference (fun i : Fin ss.length => atTruth w (ss.get i)) z|
      ∂Measure.pi (fun _ : Fin ss.length => refresh μ (1/(2048*T^2)))) < 1 := by
  let ss := scales stages
  let p := mean P (fun r => Lax641446.FiniteWeights.indicator (r w))
  let μ := (pmf P).toMeasure.prod amplitude
  let f (i : Fin ss.length) := atTruth w (ss.get i)
  have each (i:Fin ss.length) := primary_slot P w (ss.get i)
  apply Lax641446.ScoreResampling.cost (fun _ : Fin ss.length => μ) f (fun i => (each i).1) (fun i => (each i).2.1) T ht
  have eq : (∑ i, ProbabilityTheory.variance (f i) μ) = Lax641446.DemandSlots.variance p ss := by
    simp_rw [show ∀ i, ProbabilityTheory.variance (f i) μ = p*(ss.get i)^2/6 from fun i => (each i).2.2]
    rw [← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map ss (fun s => p*s^2/6))
  rw [eq]
  have len : 0 < (stages.length:ℝ) := by exact_mod_cast ok.2.2.1
  have bounds := Lax641446Proofs.DemandSlots.stage_sum p (stages.length:ℝ) stages (fun j hj => (ok.2.2.2 j hj).2)
  apply (mul_le_mul_iff_right₀ len).mp
  linarith only [bounds.2]

end
end Lax641446Proofs.ScoreResampling
