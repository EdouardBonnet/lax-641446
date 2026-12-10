import Lax641446.GradientAverages
import Lax641446Proofs.VariationMeasure

namespace Lax641446Proofs.GradientAverages
open MeasureTheory Lax641446.CellSmoothing Lax641446.VariationMeasure Lax641446.GradientAverages
open scoped Classical
noncomputable section
variable {X : Type} [MeasurableSpace X] {n : ℕ}

private def endpoints {n : ℕ} (i : Fin (n+1)) (side : Bool) (z : ℝ × Vec n) : Vec (n+1) := i.insertNth (if side then z.1 else -z.1) z.2
private theorem endpoints_m {n : ℕ} (i : Fin (n+1)) (side : Bool) : Measurable (endpoints i side) := by
  have m := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.measurable
  cases side
  · exact m.comp (measurable_fst.neg.prodMk measurable_snd)
  · exact m

private def difference {n : ℕ} (i : Fin (n+1)) (F : X × Vec (n+1) → ℝ) (z : X × ℝ × Vec n) :=
  F (z.1,endpoints i true z.2)-F (z.1,endpoints i false z.2)

private theorem diff_m {n : ℕ} (i : Fin (n+1)) (F : X × Vec (n+1) → ℝ) (mf : Measurable F) : Measurable (difference i F) :=
  (mf.comp (measurable_fst.prodMk ((endpoints_m i true).comp measurable_snd))).sub
    (mf.comp (measurable_fst.prodMk ((endpoints_m i false).comp measurable_snd)))

omit [MeasurableSpace X] in
private theorem abs_diff {n : ℕ} (i : Fin (n+1)) (F : X × Vec (n+1) → ℝ) (C : ℝ) (bd : ∀ z, |F z|≤C) (z) :
    |difference i F z|≤2*C := (abs_sub ..).trans ((add_le_add (bd _) (bd _)).trans_eq (two_mul C).symm)

private theorem signed {n : ℕ} (ξ : ℝ) (pos : 0<ξ) (i : Fin (n+1)) (F : X × Vec (n+1) → ℝ)
    (mf : Measurable F) (C : ℝ) (bd : ∀ z, |F z|≤C) (x : X) :
    atZero ξ i F x=∫ z, difference i F (x,z) ∂(half ξ).prod (law n ξ) :=
  Lax641446Proofs.VariationMeasure.signed_slice ξ pos i _ (mf.comp (measurable_const.prodMk measurable_id)) C (fun v => bd (x,v))

/--
---
conclusion: Lax641446.GradientAverages.bounded
---
Use the signed slice along the distinguished coordinate. Its two
translated evaluations are jointly measurable and their difference
has absolute value at most twice the lookup bound. The mass of the
positive half-slope measure gives the uniform derivative bound.
-/
theorem bounded (ξ : ℝ) (hξ : 0<ξ) (i : Fin n) (F : X × Vec n → ℝ) (mf : Measurable F)
    (C : ℝ) (hC : 0≤C) (bound : ∀ z, |F z|≤C) :
    Measurable (atZero ξ i F) ∧ ∀ x, |atZero ξ i F x|≤2*C*(15/(8*ξ)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have p := (Lax641446Proofs.CellSmoothing.product n ξ hξ).1
    obtain ⟨fin,_,mass,_⟩ := Lax641446Proofs.VariationMeasure.half_law ξ hξ
    let ρ := (half ξ).prod (law n ξ)
    have eq := signed ξ hξ i F mf C bound
    refine ⟨(funext eq) ▸ (diff_m i F mf).stronglyMeasurable.integral_prod_right' (ν:=ρ) |>.measurable,?_⟩
    intro x
    rw [eq]
    have norm := norm_integral_le_of_norm_le_const (μ:=ρ) (f:=fun z => difference i F (x,z)) (C:=2*C) (Filter.Eventually.of_forall fun y => abs_diff i F C bound (x,y))
    apply norm.trans
    have m : ρ.real Set.univ=(half ξ).real Set.univ := by simp [ρ,Measure.real_def,Measure.prod_apply]
    rw [m]
    exact mul_le_mul_of_nonneg_left mass (by positivity)

/--
---
conclusion: Lax641446.GradientAverages.exchange
---
Apply the signed slice to the averaged function. The two evaluations
are integrable and bounded. Move their difference through the inner
average, use Fubini for the finite slice measure, and recognize the
coordinate derivative at each background.
-/
theorem exchange (μ : Measure X) [IsProbabilityMeasure μ] (ξ : ℝ) (hξ : 0<ξ) (i : Fin n)
    (F : X × Vec n → ℝ) (mf : Measurable F) (C : ℝ) (bound : ∀ z, |F z|≤C) :
    gradient ξ (fun v => ∫ x, F (x,v) ∂μ) 0 i=∫ x, atZero ξ i F x ∂μ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have p := (Lax641446Proofs.CellSmoothing.product n ξ hξ).1
    have fin := (Lax641446Proofs.VariationMeasure.half_law ξ hξ).1
    let ρ := (half ξ).prod (law n ξ)
    have pρ : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure ((half ξ).prod (law n ξ)))
    let A := fun v => ∫ x, F (x,v) ∂μ
    have ma : Measurable A := (mf.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
    have cap (v) : |A v|≤C := (norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => F (x,v)) (C:=C) (Filter.Eventually.of_forall fun x => bound (x,v))).trans (by simp)
    have it (v) : Integrable (fun x => F (x,v)) μ := .of_bound (mf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C (Filter.Eventually.of_forall fun x => bound (x,v))
    have reg : Integrable (difference i F) (μ.prod ρ) := .of_bound (diff_m i F mf).aestronglyMeasurable (2*C) (Filter.Eventually.of_forall (abs_diff i F C bound))
    rw [Lax641446Proofs.VariationMeasure.signed_slice ξ hξ i A ma C cap]
    simp only [signed ξ hξ i F mf C bound]
    change (∫ z, A (endpoints i true z)-A (endpoints i false z) ∂ρ)=∫ x, ∫ z, difference i F (x,z) ∂ρ ∂μ
    rw [←integral_prod _ reg,integral_prod_symm _ reg]
    apply integral_congr_ae
    filter_upwards with z
    exact (integral_sub (it _) (it _)).symm

end
end Lax641446Proofs.GradientAverages
