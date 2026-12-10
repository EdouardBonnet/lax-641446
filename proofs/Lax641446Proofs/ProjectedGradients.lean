import Lax641446.ProjectedGradients
import Lax641446Proofs.CellSmoothing

namespace Lax641446Proofs.ProjectedGradients
open MeasureTheory Filter Set Lax641446.CellSmoothing Lax641446.ScoreSmoothing Lax641446.ProjectedGradients
open scoped Classical
noncomputable section

private theorem lift_m {n m : ℕ} (π : Fin m → Fin n) : Measurable (liftCells π) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply (π j)

private theorem earlier_m {n m : ℕ} (π : Fin m → Fin n) (η : ℝ) (hη : 0 < η)
    (F : Vec m → ℝ) (mf : Measurable F) : Measurable (earlier π η F) := by
  have prob := (Lax641446Proofs.CellSmoothing.product n η hη).1
  have h : Measurable (fun z : Vec m × Vec n => F (z.1+liftCells π z.2)) :=
    mf.comp (measurable_fst.add ((lift_m π).comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem commute {n m : ℕ} (π : Fin m → Fin n) (η ξ : ℝ) (hη : 0 < η) (hξ : 0 < ξ)
    (F : Vec m → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ v, |F v| ≤ C) (u : Vec n) :
    smoothed η (fun r => smoothed ξ F (liftCells π r)) u =
      smoothed ξ (earlier π η F) (liftCells π u) := by
  have prob := (Lax641446Proofs.CellSmoothing.product n η hη).1
  have prob' := (Lax641446Proofs.CellSmoothing.product m ξ hξ).1
  let f (z : Vec n × Vec m) := F (liftCells π (u+z.1)+z.2)
  have mf' : Measurable f :=
    mf.comp (((lift_m π).comp (measurable_const.add measurable_fst)).add measurable_snd)
  have int : Integrable f ((law n η).prod (law m ξ)) :=
    .of_bound mf'.aestronglyMeasurable C (Eventually.of_forall fun _ => cap _)
  change (∫ r, ∫ v, f (r,v) ∂law m ξ ∂law n η) = _
  rw [integral_integral_swap int]
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with r
  dsimp only [f,earlier]
  congr 1
  funext j
  simp [liftCells,add_right_comm]

/--
---
conclusion: Lax641446.ProjectedGradients.projection
---
Fubini interchanges the independent coarse and fine noises. A shift at
the parent becomes the same shift in every child. Differentiating this
identity in the parent direction gives the sum of the child gradients.
-/
theorem projection {n m : ℕ} (π : Fin m → Fin n) (η ξ : ℝ) (hη : 0 < η) (hξ : 0 < ξ)
    (F : Vec m → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ v, |F v| ≤ C)
    (u : Vec n) (i : Fin n) :
    gradient η (fun r => smoothed ξ F (liftCells π r)) u i =
      ∑ j, if π j = i then gradient ξ (earlier π η F) (liftCells π u) j else 0 := by
  have p := (Lax641446Proofs.CellSmoothing.product n η hη).1
  have q := (Lax641446Proofs.CellSmoothing.product m ξ hξ).1
  have cf := (Lax641446Proofs.CellSmoothing.regular ξ hξ F mf C cap).continuous.measurable.comp (lift_m π)
  have cb (r : Vec n) : |smoothed ξ F (liftCells π r)| ≤ C := by
    simpa [smoothed] using (norm_integral_le_of_norm_le_const (μ := law m ξ) (f := fun v => F (liftCells π r+v))
      (C := C) (Eventually.of_forall fun _ => cap _))
  have eb (v : Vec m) : |earlier π η F v| ≤ C := by
    simpa [earlier] using (norm_integral_le_of_norm_le_const (μ := law n η) (f := fun r => F (v+liftCells π r))
      (C := C) (Eventually.of_forall fun _ => cap _))
  let d : Vec n := Pi.single i 1
  have coarse := Lax641446Proofs.CellSmoothing.path η hη _ cf C cb u d 0
  have fine := Lax641446Proofs.CellSmoothing.path ξ hξ _ (earlier_m π η hη F mf) C eb (liftCells π u) (liftCells π d) 0
  have eq (t : ℝ) := commute π η ξ hη hξ F mf C cap (u+t • d)
  change HasDerivAt (fun t : ℝ => smoothed ξ (earlier π η F) (liftCells π (u+t • d))) _ 0 at fine
  rw [←funext eq] at fine
  simpa [Function.comp_def,d,Pi.single_apply,liftCells,ite_mul,Finset.sum_ite_eq'] using coarse.unique fine

private theorem insert_m {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun z : ℝ × Vec n => i.insertNth (α := fun _ => ℝ) z.1 z.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.measurable

private theorem bdInterval (a b C : ℝ) {f : ℝ → ℝ} (mf : Measurable f) (cap : ∀ t, |f t| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr (measure_mono (uIoc_subset_uIcc : uIoc a b ⊆ uIcc a b) |>.trans_lt isCompact_uIcc.measure_lt_top).ne
  exact Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall cap)

private theorem folded (f : ℝ → ℝ) (η : ℝ) (p : 0 < η) (hi : IntervalIntegrable f volume (-η) η) :
    (∫ b in -η..η, f b) = ∫ b in 0..η, f (-b)+f b := by
  have l := hi.mono_set (show uIcc (-η) 0 ⊆ uIcc (-η) η by
    rw [uIcc_of_le (by linarith),uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right p.le)
  have r := hi.mono_set (show uIcc 0 η ⊆ uIcc (-η) η by
    rw [uIcc_of_le p.le,uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))
  have neg : IntervalIntegrable (fun b => f (-b)) volume 0 η := by
    simpa using (IntervalIntegrable.iff_comp_neg (by finiteness)).mp l.symm
  rw [intervalIntegral.integral_add neg r,intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_add_adjacent_intervals l r]

private theorem slice_m {n : ℕ} (η : ℝ) (pos : 0 < η) (i : Fin (n+1)) (u : Vec (n+1))
    (F : Vec (n+1) → ℝ) (mf : Measurable F) : Measurable (slice η i u F) := by
  have p := (Lax641446Proofs.CellSmoothing.product n η pos).1
  have h := mf.comp (measurable_const (a := u) |>.add (insert_m i))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem slice_bd {n : ℕ} (η : ℝ) (pos : 0 < η) (i : Fin (n+1)) (u : Vec (n+1))
    (F : Vec (n+1) → ℝ) (C : ℝ) (cap : ∀ v, |F v| ≤ C) (a : ℝ) :
    |slice η i u F a| ≤ C := by
  have p := (Lax641446Proofs.CellSmoothing.product n η pos).1
  simpa [slice] using (norm_integral_le_of_norm_le_const (μ := law n η)
    (f := fun y => F (u+i.insertNth a y)) (C := C) (Eventually.of_forall fun _ => cap _))

private theorem signed {n : ℕ} (η : ℝ) (pos : 0 < η) (i : Fin (n+1)) (u : Vec (n+1))
    (F : Vec (n+1) → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ v, |F v| ≤ C) :
    gradient η F u i = ∫ b in (-η)..η, -densitySlope η b * slice η i u F b := by
  have h := (Lax641446Proofs.CellSmoothing.coordinate η pos F mf C cap u i).1
  have c : Continuous (fun b => -densitySlope η b) := by unfold densitySlope; fun_prop
  have ii := (bdInterval (-η) η C (slice_m η pos i u F mf) (slice_bd η pos i u F C cap)).continuousOn_mul c.continuousOn
  rw [h,folded _ _ pos ii]
  apply intervalIntegral.integral_congr
  intro b hb
  simp only [show densitySlope η (-b) = -densitySlope η b by simp [densitySlope]]
  ring


variable {Ω : Type} [MeasurableSpace Ω]
private theorem avg_m {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Vec n → Ω → ℝ) (mf : Measurable (Function.uncurry F)) : Measurable (averaged μ F) :=
  mf.stronglyMeasurable.integral_prod_right'.measurable

private theorem avg_bd {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Vec n → Ω → ℝ) (C : ℝ) (cap : ∀ v ω, |F v ω| ≤ C) (v : Vec n) : |averaged μ F v| ≤ C := by
  simpa [averaged] using (norm_integral_le_of_norm_le_const (μ := μ) (f := F v) (C := C)
    (Eventually.of_forall (cap v)))

/--
---
conclusion: Lax641446.ProjectedGradients.comparison
---
The signed integral on the full support uses the derivative of the
parent density. Subtract the two signed integrals. Moving absolute
values successively inside the shift integral, the other cell noises,
and the shared random background gives the stated raw comparison.
-/
theorem comparison {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (η : ℝ) (hη : 0 < η)
    (F G : Vec (n+1) → Ω → ℝ) (mf : Measurable (Function.uncurry F))
    (mg : Measurable (Function.uncurry G)) (C : ℝ) (cf : ∀ v ω, |F v ω| ≤ C)
    (cg : ∀ v ω, |G v ω| ≤ C) (u : Vec (n+1)) (i : Fin (n+1)) :
    |gradient η (averaged μ F) u i-gradient η (averaged μ G) u i| ≤ cost μ η F G u i := by
  have p := (Lax641446Proofs.CellSmoothing.product n η hη).1
  let V (a : ℝ) (y : Vec n) := u+i.insertNth a y
  let D (v : Vec (n+1)) (ω : Ω) := |F v ω-G v ω|
  have mD : Measurable (Function.uncurry D) := continuous_abs.measurable.comp (mf.sub mg)
  have cD (v) (ω) : |D v ω| ≤ C+C :=
    (abs_abs _).le.trans ((abs_sub _ _).trans (add_le_add (cf v ω) (cg v ω)))
  have c : Continuous (fun b => -densitySlope η b) := by unfold densitySlope; fun_prop
  have c' : Continuous (fun b => |densitySlope η b|) := by unfold densitySlope; fun_prop
  let S (H : Vec (n+1) → Ω → ℝ) := slice η i u (averaged μ H)
  have mS (H : Vec (n+1) → Ω → ℝ) (mH : Measurable (Function.uncurry H)) : Measurable (S H) :=
    slice_m η hη i u _ (avg_m μ H mH)
  have capS (H : Vec (n+1) → Ω → ℝ) (K : ℝ) (ch : ∀ v ω, |H v ω| ≤ K) := slice_bd η hη i u _ K (avg_bd μ H K ch)
  have it (H : Vec (n+1) → Ω → ℝ) (mH : Measurable (Function.uncurry H)) (ch : ∀ v ω, |H v ω| ≤ C) :
      IntervalIntegrable (fun a => -densitySlope η a*S H a) volume (-η) η :=
    (bdInterval (-η) η C (mS H mH) (capS H C ch)).continuousOn_mul c.continuousOn
  rw [signed η hη i u _ (avg_m μ F mf) C (avg_bd μ F C cf),
      signed η hη i u _ (avg_m μ G mg) C (avg_bd μ G C cg),←intervalIntegral.integral_sub (it F mf cf) (it G mg cg)]
  have leη : -η ≤ η := by linarith
  apply (intervalIntegral.abs_integral_le_integral_abs leη).trans
  have rint := (bdInterval (-η) η (C+C) (mS D mD) (capS D (C+C) cD)).continuousOn_mul c'.continuousOn
  apply intervalIntegral.integral_mono_on leη ((it F mf cf).sub (it G mg cg)).abs rint
  intro a ha
  change |(-densitySlope η a)*S F a-(-densitySlope η a)*S G a| ≤ |densitySlope η a| * S D a
  rw [←mul_sub,abs_mul,abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have intH (H : Vec (n+1) → Ω → ℝ) (mH : Measurable (Function.uncurry H)) (K : ℝ) (ch : ∀ v ω, |H v ω| ≤ K) :
      Integrable (fun y => averaged μ H (V a y)) (law n η) := by
    have mv : Measurable (V a) := (measurable_const (a := u)).add ((insert_m i).comp (measurable_const.prodMk measurable_id))
    exact Integrable.of_bound ((avg_m μ H mH).comp mv).aestronglyMeasurable K
      (Eventually.of_forall fun y => avg_bd μ H K ch _)
  change |(∫ y, averaged μ F (V a y) ∂law n η)-(∫ y, averaged μ G (V a y) ∂law n η)| ≤ _
  rw [←integral_sub (intH F mf C cf) (intH G mg C cg)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((intH F mf C cf).sub (intH G mg C cg)).abs (intH D mD (C+C) cD)
  intro y
  let v := V a y
  have integr (H : Vec (n+1) → Ω → ℝ) (mH : Measurable (Function.uncurry H)) (ch : ∀ v ω, |H v ω| ≤ C) :
      Integrable (H v) μ := Integrable.of_bound (mH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C (Eventually.of_forall (ch v))
  change |(∫ ω, F v ω ∂μ)-(∫ ω, G v ω ∂μ)| ≤ ∫ ω, |F v ω-G v ω| ∂μ
  rw [←integral_sub (integr F mf cf) (integr G mg cg)]
  exact abs_integral_le_integral_abs

/--
---
conclusion: Lax641446.ProjectedGradients.funded
---
Use shared background samples for both lookups. Give the fine lookup
one independent vector of fresh cell noises. Its parent derivative is
the sum over children, and summing the common-noise comparison over the
parents gives the full projected-gradient bound.
-/
theorem funded {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] (π : Fin m → Fin (n+1)) (μ : Measure Ω) [IsProbabilityMeasure μ] (η ξ : ℝ)
    (hη : 0 < η) (hξ : 0 < ξ) (F : Vec m → Ω → ℝ) (G : Vec (n+1) → Ω → ℝ)
    (mf : Measurable (Function.uncurry F)) (mg : Measurable (Function.uncurry G)) (C : ℝ)
    (cf : ∀ v ω, |F v ω| ≤ C) (cg : ∀ v ω, |G v ω| ≤ C) (u : Vec (n+1)) :
    (∑ i, |(∑ j, if π j = i then gradient ξ (earlier π η (averaged μ F)) (liftCells π u) j else 0)
       - gradient η (averaged μ G) u i|) ≤ projectedCost π μ η ξ F G u := by
  have p := (Lax641446Proofs.CellSmoothing.product m ξ hξ).1
  let ν := (law m ξ).prod μ
  have mw : Measurable (Function.uncurry (withFine π F)) :=
    mf.comp ((((lift_m π).comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have mo : Measurable (Function.uncurry (withoutFine m G)) :=
    mg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have we : averaged ν (withFine π F) = fun r => smoothed ξ (averaged μ F) (liftCells π r) := by
    funext r
    apply integral_prod
    exact .of_bound (mw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C (Eventually.of_forall fun _ => cf _ _)
  have oe : averaged ν (withoutFine m G) = averaged μ G := by
    funext r
    change (∫ z : Vec m × Ω, G r z.2 ∂(law m ξ).prod μ) = ∫ ω, G r ω ∂μ
    rw [integral_fun_snd (G r)]
    simp
  unfold projectedCost
  apply Finset.sum_le_sum
  intro i _
  rw [←projection π η ξ hη hξ _ (avg_m μ F mf) C (avg_bd μ F C cf) u i,←we,←oe]
  exact comparison ν η hη _ _ mw mo C (fun _ _ => cf _ _) (fun _ _ => cg _ _) u i

/--
---
conclusion: Lax641446.ProjectedGradients.truth
---
The two evaluations at a witness contain the same parent shift, which
cancels. Its child receives fresh noise of magnitude at most the fine
scale. The remaining mean displacement is charged once per parent with
weight equal to the integral of the absolute coarse density derivative.
-/
theorem truth {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] (π : Fin m → Fin (n+1)) (μ : Measure Ω) [IsProbabilityMeasure μ] (η ξ : ℝ)
    (hη : 0 < η) (hξ : 0 < ξ) (j : Fin m) (A B : Ω → ℝ) (mA : Measurable A) (mB : Measurable B)
    (int : Integrable (fun ω => |A ω-B ω|) μ) (u : Vec (n+1)) :
    projectedCost π μ η ξ (fun v ω => A ω+v j) (fun r ω => B ω+r (π j)) u ≤
      ((n+1:ℕ):ℝ)*(15/(8*η))*((∫ ω, |A ω-B ω| ∂μ)+ξ) := by
  have p := (Lax641446Proofs.CellSmoothing.product n η hη).1
  have q := (Lax641446Proofs.CellSmoothing.product m ξ hξ).1
  let ν := (law m ξ).prod μ
  let f (z : Vec m × Ω) := |(A z.2-B z.2)+z.1 j|
  let g (z : Vec m × Ω) := |A z.2-B z.2|+ξ
  have mg : Integrable g ν := (int.comp_snd (law m ξ)).add (integrable_const ξ)
  have mf : Measurable f := continuous_abs.measurable.comp (((mA.comp measurable_snd).sub (mB.comp measurable_snd)).add
    ((measurable_pi_apply j).comp measurable_fst))
  have bounded : ∀ᵐ z ∂ν, f z ≤ g z := by
    have ae : ∀ᵐ z ∂ν, ∀ k, |z.1 k| ≤ ξ := measurePreserving_fst.quasiMeasurePreserving.ae
      (Lax641446Proofs.CellSmoothing.product m ξ hξ).2.2
    filter_upwards [ae] with z hz
    exact (abs_add_le ..).trans (add_le_add le_rfl (hz j))
  have fi : Integrable f ν := mg.mono' mf.aestronglyMeasurable (bounded.mono fun z hz => by simpa [f] using hz)
  have av : (∫ z, f z ∂ν) ≤ (∫ ω, |A ω-B ω| ∂μ)+ξ := by
    apply (integral_mono_ae fi mg bounded).trans_eq
    rw [show (∫ z, g z ∂ν)=(∫ z : Vec m × Ω, |A z.2-B z.2| ∂ν)+∫ _, ξ ∂ν from
      integral_add (int.comp_snd (law m ξ)) (integrable_const ξ)]
    rw [show (∫ z : Vec m × Ω, |A z.2-B z.2| ∂ν) = (law m ξ).real univ • ∫ ω, |A ω-B ω| ∂μ from integral_fun_snd (fun ω => |A ω-B ω|)]
    simp [ν]
  let Z := ∫ z, f z ∂ν
  have z0 : 0 ≤ Z := integral_nonneg fun _ => abs_nonneg _
  have leη : -η ≤ η := by linarith
  have weight : (∫ b in (-η)..η, |densitySlope η b|) ≤ 15/(8*η) := by
    obtain ⟨cd,compact,der,_,mass,_⟩ := Lax641446Proofs.ScoreSmoothing.kernel η hη
    have cont : Continuous (densitySlope η) := by unfold densitySlope; fun_prop
    have supp : HasCompactSupport (densitySlope η) := by
      rw [←show deriv (density η)=densitySlope η from funext fun b => (der b).deriv]
      exact compact.deriv
    rw [intervalIntegral.integral_of_le leη,←mass]
    exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => abs_nonneg _)
      (cont.integrable_of_hasCompactSupport supp).abs
  have each (i : Fin (n+1)) :
      cost ν η (withFine π (fun v ω => A ω+v j)) (withoutFine m (fun r ω => B ω+r (π j))) u i =
        (∫ b in (-η)..η, |densitySlope η b|)*Z := by
    have cancel (v : Vec (n+1)) (z : Vec m × Ω) :
        |withFine π (fun v ω => A ω+v j) v z-withoutFine m (fun r ω => B ω+r (π j)) v z| = f z := by
      dsimp [withFine,withoutFine,liftCells,f]
      congr 1
      ring
    simp [cost,cancel,intervalIntegral.integral_mul_const,Z]
  unfold projectedCost
  change (∑ i, cost ν η _ _ u i) ≤ _
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right weight z0).trans (mul_le_mul_of_nonneg_left av (by positivity))) (by positivity)

end
end Lax641446Proofs.ProjectedGradients
