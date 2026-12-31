import Lax641446.VariationMeasure
import Lax641446Proofs.CellSmoothing

namespace Lax641446Proofs.VariationMeasure
open MeasureTheory Set Lax641446.CellSmoothing Lax641446.ScoreSmoothing Lax641446.VariationMeasure
open scoped Classical ENNReal
noncomputable section

private theorem slope_m (ξ : ℝ) : Continuous (fun t => |densitySlope ξ t|) := by unfold densitySlope; fun_prop

/--
---
conclusion: Lax641446.VariationMeasure.integrate
---
The Radon–Nikodym density is the absolute slope. It is continuous and
finite everywhere, so integration against the weighted measure gives
the interval integral with this multiplier.
-/
theorem integrate (lo hi ξ : ℝ) (le : lo≤hi) (g : ℝ → ℝ) :
    (∫ t, g t ∂slopeLaw lo hi ξ) = ∫ t in lo..hi, |densitySlope ξ t| * g t := by
  have md : Measurable (fun t => ENNReal.ofReal |densitySlope ξ t|) := ENNReal.measurable_ofReal.comp (slope_m ξ).measurable
  rw [slopeLaw,integral_withDensity_eq_integral_toReal_smul md (.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le le]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

private theorem finite (lo hi ξ : ℝ) : IsFiniteMeasure (slopeLaw lo hi ξ) := by
  have hi := (slope_m ξ).integrableOn_Icc (μ:=volume) (a:=lo) (b:=hi)
  refine ⟨?_⟩
  rw [slopeLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,←ofReal_integral_eq_lintegral_ofReal
    (hi.mono_set Ioc_subset_Icc_self) (.of_forall fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_lt_top

private theorem support (lo hi ξ : ℝ) : ∀ᵐ t ∂slopeLaw lo hi ξ, t∈Ioc lo hi :=
  ((Measure.ae_le_iff_absolutelyContinuous).2 (withDensity_absolutelyContinuous _ _)) (ae_restrict_mem measurableSet_Ioc)

private theorem outside (ξ : ℝ) (pos : 0<ξ) (t : ℝ) (ht : t∉Icc (-ξ) ξ) : |densitySlope ξ t|=0 := by
  have lt : ξ < |t| := lt_of_not_ge fun le => ht (abs_le.mp le)
  have sq : ξ^2≤t^2 := by simpa only [sq_abs] using (sq_le_sq₀ pos.le (abs_nonneg t)).mpr lt.le
  have le : 1-t^2/ξ^2≤0 := sub_nonpos.mpr ((one_le_div (sq_pos_of_pos pos)).mpr sq)
  simp [densitySlope,max_eq_right le]

/--
---
conclusion: Lax641446.VariationMeasure.full_law
---
The full interval contains the support of the slope. Its integral is
the total variation of the quartic density and equals the stated mass.
-/
theorem full_law (ξ : ℝ) (h : 0<ξ) :
    IsFiniteMeasure (full ξ) ∧ (∀ᵐ t ∂full ξ, |t|≤ξ) ∧ (full ξ).real univ=15/(8*ξ) := by
  have fin := finite (-ξ) ξ ξ
  refine ⟨fin,(support (-ξ) ξ ξ).mono fun _ ht => abs_le.mpr ⟨ht.1.le,ht.2⟩,?_⟩
  have val := Lax641446.VariationMeasure.integrate (-ξ) ξ ξ (by linarith) (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one] at val
  rw [full,val,intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (outside ξ h)]
  exact (Lax641446.ScoreSmoothing.kernel ξ h).2.2.2.2.1

private theorem down (ξ : ℝ) (h : 0<ξ) {t : ℝ} (pos : 0≤t) : |densitySlope ξ t|= -densitySlope ξ t := by
  apply abs_of_nonpos
  unfold densitySlope
  have s : 0≤15/(4*ξ^3) := by positivity
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s) pos) (le_max_right _ _)

/--
---
conclusion: Lax641446.VariationMeasure.half_law
---
Restricting the absolute derivative to the positive half only decreases
its mass. On that interval the derivative is nonpositive and the
normalized first moment is the endpoint displacement identity.
-/
theorem half_law (ξ : ℝ) (h : 0<ξ) :
    IsFiniteMeasure (half ξ) ∧ (∀ᵐ t ∂half ξ, 0≤t ∧ t≤ξ) ∧
    (half ξ).real univ≤15/(8*ξ) ∧ (∫ t, 2*t ∂half ξ)=1 := by
  have a := finite 0 ξ ξ
  have f := Lax641446.VariationMeasure.full_law ξ h
  have b := f.1
  refine ⟨a,(support 0 ξ ξ).mono fun _ ht => ⟨ht.1.le,ht.2⟩,?_,?_⟩
  · rw [←f.2.2]
    apply ENNReal.toReal_mono (measure_ne_top (full ξ) _)
    simp only [half,full,slopeLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_left (by linarith)) le_rfl) le_rfl
  · rw [half,Lax641446.VariationMeasure.integrate _ _ _ h.le]
    refine Eq.trans (intervalIntegral.integral_congr (fun t ht => ?_)) (Lax641446.ScoreSmoothing.kernel ξ h).2.2.2.2.2
    rw [uIcc_of_le h.le] at ht
    rw [down ξ h ht.1,mul_comm]

/--
---
conclusion: Lax641446.VariationMeasure.slice
---
The positive derivative measure supplies the tested coordinate and
the remaining coordinates have their independent smoothing law.
Fubini gives the original raw variation integral.
-/
theorem slice {n : ℕ} (ξ : ℝ) (h : 0<ξ) (i : Fin (n+1)) (F : Vec (n+1) → ℝ)
    (mf : Measurable F) (C : ℝ) (bound : ∀ v, |F v|≤C) :
    Lax641446.CellSmoothing.raw ξ i 0 F =
    ∫ z : ℝ × Vec n, |F (i.insertNth z.1 z.2)-F (i.insertNth (-z.1) z.2)|
      ∂(half ξ).prod (Lax641446.CellSmoothing.law n ξ) := by
  have := (Lax641446.VariationMeasure.half_law ξ h).1
  have := (Lax641446.CellSmoothing.product n ξ h).1
  let g := fun z : ℝ × Vec n => |F (i.insertNth z.1 z.2)-F (i.insertNth (-z.1) z.2)|
  have ins := Lax641446Proofs.CellSmoothing.insert_m i
  have mg : Measurable g := continuous_abs.measurable.comp ((mf.comp ins).sub (mf.comp (ins.comp (measurable_fst.neg.prodMk measurable_snd))))
  have int : Integrable g ((half ξ).prod (Lax641446.CellSmoothing.law n ξ)) := by
    apply Integrable.of_bound mg.aestronglyMeasurable (C+C)
    filter_upwards with z
    change ‖|_-_|‖≤C+C
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub ..).trans (add_le_add (bound _) (bound _))
  rw [integral_prod _ int,half,Lax641446.VariationMeasure.integrate _ _ _ h.le]
  unfold Lax641446.CellSmoothing.raw
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le h.le] at ht
  dsimp only
  rw [down ξ h ht.1]

/--
---
conclusion: Lax641446.VariationMeasure.signed_slice
---
Pairing opposite values of the tested coordinate gives the signed
derivative. The two bounded slices are integrable under the remaining
product noise, which puts their difference under a common integral.
-/
theorem signed_slice {n : ℕ} (ξ : ℝ) (h : 0<ξ) (i : Fin (n+1)) (F : Vec (n+1) → ℝ)
    (mf : Measurable F) (C : ℝ) (bound : ∀ v, |F v|≤C) :
    Lax641446.CellSmoothing.gradient ξ F 0 i =
    ∫ z : ℝ × Vec n, F (i.insertNth z.1 z.2)-F (i.insertNth (-z.1) z.2)
      ∂(half ξ).prod (Lax641446.CellSmoothing.law n ξ) := by
  have := (Lax641446.VariationMeasure.half_law ξ h).1
  have := (Lax641446.CellSmoothing.product n ξ h).1
  let ν := Lax641446.CellSmoothing.law n ξ
  have ins := Lax641446Proofs.CellSmoothing.insert_m i
  have fiber (t : ℝ) : Integrable (fun y => F (i.insertNth t y)) ν := by
    apply Integrable.of_bound (mf.comp (ins.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable C
    exact .of_forall fun y => bound _
  let g := fun z : ℝ × Vec n => F (i.insertNth z.1 z.2)-F (i.insertNth (-z.1) z.2)
  have mg : Measurable g := (mf.comp ins).sub (mf.comp (ins.comp (measurable_fst.neg.prodMk measurable_snd)))
  have int : Integrable g ((half ξ).prod (Lax641446.CellSmoothing.law n ξ)) := by
    apply Integrable.of_bound mg.aestronglyMeasurable (C+C)
    exact .of_forall fun z => (abs_sub ..).trans (add_le_add (bound _) (bound _))
  rw [(Lax641446.CellSmoothing.coordinate ξ h F mf C bound 0 i).1,integral_prod _ int,half,Lax641446.VariationMeasure.integrate _ _ _ h.le]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le h.le] at ht
  dsimp only
  rw [down ξ h ht.1]
  apply congrArg ((-densitySlope ξ t) * ·)
  unfold Lax641446.CellSmoothing.slice
  simp only [zero_add]
  exact (integral_sub (fiber t) (fiber (-t))).symm

end
end Lax641446Proofs.VariationMeasure
