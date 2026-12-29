import Lax641446.HistoryPrices
import Lax641446Proofs.ScoreIntegrals
import Lax641446.ProjectionComparisons
import Lax641446Proofs.NamedComparison
import Lax641446Proofs.ProjectedGradients
import Lax641446Proofs.VariationMeasure

namespace Lax641446Proofs.ProjectionComparisons
open MeasureTheory Set Filter Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ComparisonTemplates
open Lax641446.CellSmoothing Lax641446.ProjectedGradients Lax641446.FiniteWeights Lax641446.ProjectionComparisons
open scoped Classical NNReal
noncomputable section
variable {b a n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

private theorem lookup_m {j : ℕ} : Measurable (fun z : Fin j × Vec j => z.2 z.1) :=
  measurable_from_prod_countable_right measurable_pi_apply

private theorem child_m (X : State b a n m Ω) : Measurable (Function.uncurry X.child) :=
  measurable_pi_lambda _ fun w => (((measurable_pi_apply w).comp X.fine_m).comp measurable_fst).add
    (lookup_m.comp (((X.cell_m w).comp measurable_fst).prodMk measurable_snd))

private theorem old_m (X : State b a n m Ω) : Measurable (Function.uncurry X.old) :=
  measurable_pi_lambda _ fun w => (((measurable_pi_apply w).comp X.coarse_m).comp measurable_fst).add
    (lookup_m.comp ((((measurable_of_finite X.parent).comp (X.cell_m w)).comp measurable_fst).prodMk measurable_snd))

private theorem ends_m (X : State b a n m Ω) (i : Fin (n+1)) (side : Bool) : Measurable (X.ends i side) := by
  have r : Measurable (fun z : Ω × Noises n m => i.insertNth (α:=fun _ => ℝ) z.2.1 z.2.2.1) :=
    (Lax641446Proofs.CellSmoothing.insert_m i).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  cases side
  · have lift : Measurable (liftCells X.parent) := measurable_pi_lambda _ fun j => measurable_pi_apply (X.parent j)
    exact (child_m X).comp (measurable_fst.prodMk ((lift.comp r).add (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · exact (old_m X).comp (measurable_fst.prodMk r)

private theorem noise_law (n m : ℕ) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) :
    IsFiniteMeasure (noise n m η ξ) ∧ (noise n m η ξ).real univ=15/(8*η) := by
  have u := Lax641446Proofs.VariationMeasure.full_law η hp
  have := u.1
  have := (Lax641446Proofs.CellSmoothing.product n η hp).1
  have := (Lax641446Proofs.CellSmoothing.product m ξ hq).1
  unfold noise
  refine ⟨inferInstance,?_⟩
  rw [←univ_prod_univ,measureReal_prod_prod,probReal_univ (μ:=(law n η).prod (law m ξ)),mul_one,u.2.2]

private theorem draw (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) (i : Fin (n+1)) :
    ∀ᵐ z ∂noise n m η ξ, (∀ j, |(i.insertNth (α:=fun _ => ℝ) z.1 z.2.1) j|≤η) ∧ ∀ j, |z.2.2 j|≤ξ := by
  let D := Lax641446.VariationMeasure.full η
  let Y := law n η
  let Z := law m ξ
  have d := Lax641446Proofs.VariationMeasure.full_law η hp
  have y := Lax641446Proofs.CellSmoothing.product n η hp
  have z := Lax641446Proofs.CellSmoothing.product m ξ hq
  have : IsFiniteMeasure D := d.1
  have : IsProbabilityMeasure Y := y.1
  have : IsProbabilityMeasure Z := z.1
  have both := ((Measure.quasiMeasurePreserving_fst (μ:=Y) (ν:=Z)).ae y.2.2).and ((Measure.quasiMeasurePreserving_snd (μ:=Y) (ν:=Z)).ae z.2.2)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=D) (ν:=Y.prod Z)).ae d.2.1,
    (Measure.quasiMeasurePreserving_snd (μ:=D) (ν:=Y.prod Z)).ae both] with q h h'
  refine ⟨fun j => i.succAboveCases ?_ (fun k => ?_) j,h'.2⟩
  · simpa only [Fin.insertNth_apply_same] using h
  · simpa only [Fin.insertNth_apply_succAbove] using h'.1 k

private def sample (X : State b a n m Ω) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) (i : Fin (n+1)) :
    Lax641446.NamedComparison.Sample b a (Ω × Noises n m) where
  law := X.law.prod (noise n m η ξ)
  finite := by have := X.prob; have := (noise_law n m η ξ hp hq).1; infer_instance
  names z _ := X.names z.1
  score := X.ends i
  names_m := (measurable_of_finite (fun l : Names b a => fun _ : Bool => l)).comp (X.names_m.comp measurable_fst)
  score_m := ends_m X i
  reads z side w v eq := by
    obtain ⟨hf,hc,hl⟩ := X.rows _ w v eq
    cases side <;> simp [State.ends,State.child,State.old,hf,hc,hl]

private theorem bounded (X : State b a n m Ω) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) (R : ℕ)
    (room : ∀ᵐ x ∂X.law, ∀ w, max |X.fine x w| |X.coarse x w|+η+ξ≤R) (i : Fin (n+1)) :
    ∀ᵐ z ∂X.law.prod (noise n m η ξ), ∀ side w, |X.ends i side z w|≤R := by
  have := X.prob
  have := (noise_law n m η ξ hp hq).1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=X.law) (ν:=noise n m η ξ)).ae room,
    (Measure.quasiMeasurePreserving_snd (μ:=X.law) (ν:=noise n m η ξ)).ae (draw η ξ hp hq i)] with z hz h side w
  let r := i.insertNth (α:=fun _ => ℝ) z.2.1 z.2.2.1
  let j := X.cell z.1 w
  cases side
  · change |X.fine z.1 w+(r (X.parent j)+z.2.2.2 j)|≤R
    have e := abs_add_le (r (X.parent j)) (z.2.2.2 j)
    have f := abs_add_le (X.fine z.1 w) (r (X.parent j)+z.2.2.2 j)
    linarith [h.1 (X.parent j),h.2 j,hz w,le_max_left |X.fine z.1 w| |X.coarse z.1 w|]
  · change |X.coarse z.1 w+r (X.parent j)|≤R
    linarith [abs_add_le (X.coarse z.1 w) (r (X.parent j)),h.1 (X.parent j),hz w,le_max_right |X.fine z.1 w| |X.coarse z.1 w|]

private theorem witness (X : State b a n m Ω) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) (R : ℕ)
    (room : ∀ᵐ x ∂X.law, ∀ w, max |X.fine x w| |X.coarse x w|+η+ξ≤R) (w : Assignment b) (i : Fin (n+1)) :
    let μ := X.law.prod (noise n m η ξ)
    let d := fun z => |X.ends i false z w-X.ends i true z w|
    Integrable d μ ∧ (∫ z, d z ∂μ)≤15/(8*η)*((∫ x, |X.fine x w-X.coarse x w| ∂X.law)+ξ) := by
  let N := noise n m η ξ
  let q (x : Ω) := |X.fine x w-X.coarse x w|
  let g (z : Ω × Noises n m) := q z.1+ξ
  have := X.prob
  have hn := noise_law n m η ξ hp hq
  have : IsFiniteMeasure N := hn.1
  have mq : Measurable q := continuous_abs.measurable.comp (((measurable_pi_apply w).comp X.fine_m).sub ((measurable_pi_apply w).comp X.coarse_m))
  have qi : Integrable q X.law := by
    apply Integrable.of_bound mq.aestronglyMeasurable (2*R)
    filter_upwards [room] with x h
    change |q x|≤_
    simp only [q,abs_abs]
    linarith [abs_sub (X.fine x w) (X.coarse x w),h w,le_max_left |X.fine x w| |X.coarse x w|,le_max_right |X.fine x w| |X.coarse x w|]
  have ig : Integrable g (X.law.prod N) := (qi.add (integrable_const ξ)).comp_fst N
  have md : Measurable (fun z => |X.ends i false z w-X.ends i true z w|) := continuous_abs.measurable.comp (((measurable_pi_apply w).comp (ends_m X i false)).sub ((measurable_pi_apply w).comp (ends_m X i true)))
  have upper : ∀ᵐ z ∂X.law.prod N, |X.ends i false z w-X.ends i true z w|≤g z := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=X.law) (ν:=N)).ae (draw η ξ hp hq i)] with z hz
    let j := X.cell z.1 w
    let r := i.insertNth (α:=fun _ => ℝ) z.2.1 z.2.2.1
    change |X.fine z.1 w+(r (X.parent j)+z.2.2.2 j)-(X.coarse z.1 w+r (X.parent j))|≤ q z.1+ξ
    rw [show X.fine z.1 w+(r (X.parent j)+z.2.2.2 j)-(X.coarse z.1 w+r (X.parent j))= X.fine z.1 w-X.coarse z.1 w+z.2.2.2 j by ring]
    exact (abs_add_le ..).trans (add_le_add le_rfl (hz.2 j))
  have ii := ig.mono' md.aestronglyMeasurable (upper.mono fun z hz => by simpa only [Real.norm_eq_abs,abs_abs] using hz)
  refine ⟨ii,(integral_mono_ae ii ig upper).trans_eq ?_⟩
  change (∫ z : Ω × Noises n m, (q z.1+ξ) ∂X.law.prod N)=_
  rw [integral_fun_fst (fun x => q x+ξ),integral_add qi (integrable_const ξ),integral_const,probReal_univ (μ:=X.law),one_smul,show N.real univ=15/(8*η) from hn.2,smul_eq_mul]

private theorem color (u v : Bool) : |indicator u-indicator v|=disagree u v := by
  cases u <;> cases v <;> norm_num [Lax641446.FiniteWeights.indicator,disagree]

private def cut (X : State b a n m Ω) (h : Score b → Bool) (i : Fin (n+1)) (z : Ω × Noises n m) :=
  disagree (h (X.ends i false z)) (h (X.ends i true z))

private theorem cut_m (X : State b a n m Ω) (h : Score b → Bool) (mh : Measurable h) (i : Fin (n+1)) :
    Measurable (cut X h i) := (measurable_of_finite (Function.uncurry disagree)).comp
      ((mh.comp (ends_m X i false)).prodMk (mh.comp (ends_m X i true)))

private theorem cut_bd (X : State b a n m Ω) (h : Score b → Bool) (i : Fin (n+1)) (z : Ω × Noises n m) :
    ‖cut X h i z‖≤1 := by unfold cut disagree; split <;> norm_num

private theorem pointwise (X : State b a n m Ω) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ)
    (h : Score b → Bool) (mh : Measurable h) (x : Ω) :
    X.error η ξ h x ≤ ∑ i : Fin (n+1), ∫ z, cut X h i (x,z) ∂noise n m η ξ := by
  let δ := Measure.dirac ()
  have : IsProbabilityMeasure δ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  let F (v : Vec m) (_ : Unit) := indicator (h (X.child x v))
  let G (v : Vec (n+1)) (_ : Unit) := indicator (h (X.old x v))
  have mf : Measurable (Function.uncurry F) := (measurable_of_finite indicator).comp (mh.comp ((child_m X).comp (measurable_const.prodMk measurable_fst)))
  have mg : Measurable (Function.uncurry G) := (measurable_of_finite indicator).comp (mh.comp ((old_m X).comp (measurable_const.prodMk measurable_fst)))
  have ind (u : Bool) : |indicator u|≤1 := by cases u <;> norm_num [Lax641446.FiniteWeights.indicator]
  have p := Lax641446Proofs.ProjectedGradients.funded X.parent δ η ξ hp hq F G mf mg 1 (fun _ _ => ind _) (fun _ _ => ind _) 0
  have af : averaged δ F=fun v => indicator (h (X.child x v)) := by funext v; simp [averaged,F]
  have ag : averaged δ G=fun v => indicator (h (X.old x v)) := by funext v; simp [averaged,G]
  rw [af,ag,show liftCells X.parent 0=0 from rfl] at p
  apply p.trans_eq
  have := (Lax641446Proofs.VariationMeasure.full_law η hp).1
  have := (Lax641446Proofs.CellSmoothing.product n η hp).1
  have := (Lax641446Proofs.CellSmoothing.product m ξ hq).1
  have := (noise_law n m η ξ hp hq).1
  unfold projectedCost
  apply Finset.sum_congr rfl
  intro i _
  let observed (r : Vec (n+1)) (v : Vec m) := disagree (h (X.child x (liftCells X.parent r+v))) (h (X.old x r))
  have inn (r : Vec (n+1)) : (∫ z, |withFine X.parent F r z-withoutFine m G r z| ∂(law m ξ).prod δ)=∫ v, observed r v ∂law m ξ := by
    let g (v : Vec m) := |indicator (h (X.child x (liftCells X.parent r+v)))-indicator (h (X.old x r))|
    change (∫ z : Vec m × Unit, g z.1 ∂(law m ξ).prod δ)=_
    rw [integral_fun_fst g,probReal_univ,one_smul]
    exact integral_congr_ae (Eventually.of_forall fun v => color _ _)
  simp only [cost,zero_add,inn]
  rw [←Lax641446Proofs.VariationMeasure.integrate (-η) η η (by linarith)]
  have mi := (cut_m X h mh i).comp (measurable_const (a:=x) |>.prodMk measurable_id)
  have ii : Integrable (fun z => cut X h i (x,z)) (noise n m η ξ) := .of_bound mi.aestronglyMeasurable 1 (Eventually.of_forall fun z => cut_bd ..)
  change (∫ t, _ ∂Lax641446.VariationMeasure.full η)=∫ z, _ ∂(Lax641446.VariationMeasure.full η).prod ((law n η).prod (law m ξ))
  rw [integral_prod _ ii]
  apply integral_congr_ae
  filter_upwards with t
  have inner : Integrable (fun z : Vec n × Vec m => cut X h i (x,t,z)) ((law n η).prod (law m ξ)) := .of_bound
    (mi.comp (measurable_const (a:=t) |>.prodMk measurable_id)).aestronglyMeasurable 1 (Eventually.of_forall fun z => cut_bd ..)
  rw [integral_prod _ inner]
  rfl

theorem realized_raw (X : State b a n m Ω) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) (R : ℕ)
    (room : ∀ᵐ x ∂X.law, ∀ w, max |X.fine x w| |X.coarse x w|+η+ξ≤R) :
    ∃ S : Scheme b a, Lax641446.HistoryPrices.Accounts S (fun g =>
      ∑ i, ∫ z, g (X.ends i false z) (X.ends i true z) ∂X.law.prod (noise n m η ξ)) ∧
      S.bounded R ∧ S.raw (fun _ _ => 1)=(n+1:ℕ)*(15/(8*η)) ∧
      (∀ w, S.raw (fun A B => |A w-B w|)≤(n+1:ℕ)*(15/(8*η))*((∫ x, |X.fine x w-X.coarse x w| ∂X.law)+ξ)) ∧
      ∀ h : Score b → Bool, Measurable h → (∫ x, X.error η ξ h x ∂X.law)≤S.raw (fun A B => disagree (h A) (h B)) := by
  let N := noise n m η ξ
  have hn := noise_law n m η ξ hp hq
  have : IsFiniteMeasure N := hn.1
  have := X.prob
  let V i := Lax641446.NamedComparison.scheme (sample X η ξ hp hq i) 1
  let U := combine (Nat.succ_pos n) V
  have sup i := Lax641446Proofs.NamedComparison.support (sample X η ξ hp hq i) 1 R (bounded X η ξ hp hq R room i)
  have rep (g : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry g))
      (ig : ∀ i, Integrable (fun z => g (X.ends i false z) (X.ends i true z)) (X.law.prod N)) :
      U.raw g=∑ i, ∫ z, g (X.ends i false z) (X.ends i true z) ∂X.law.prod N := by
    rw [Lax641446Proofs.ComparisonTemplates.sum _ _ _ mg]
    exact Finset.sum_congr rfl fun i _ => by simpa only [V,sample,NNReal.coe_one,one_mul] using Lax641446Proofs.NamedComparison.raw (sample X η ξ hp hq i) 1 g mg (ig i)
  have integral (g : Score b → Score b → ℝ) (mg : Lax641446.FiniteLaws.Test g) :=
    rep g mg.1 (fun i => ScoreIntegrals.integrable _ mg (ends_m X i false) (ends_m X i true))
  refine ⟨U,integral,Lax641446Proofs.ComparisonTemplates.bounded_sum _ V R (fun i => (sup i).1),?_,?_,?_⟩
  · rw [rep _ measurable_const (fun _ => integrable_const _)]
    have mass : (X.law.prod N).real univ=15/(8*η) := by
      rw [←univ_prod_univ,measureReal_prod_prod,probReal_univ (μ:=X.law),one_mul,hn.2]
    simp only [integral_const,smul_eq_mul,mul_one,mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · intro w
    have good i := witness X η ξ hp hq R room w i
    rw [rep (fun A B => |A w-B w|) (continuous_abs.measurable.comp (((measurable_pi_apply w).comp measurable_fst).sub ((measurable_pi_apply w).comp measurable_snd))) (fun i => (good i).1)]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => (good i).2
  · intro h mh
    have mg : Measurable (Function.uncurry (fun A B : Score b => disagree (h A) (h B))) :=
      (measurable_of_finite (Function.uncurry disagree)).comp ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd))
    have it i : Integrable (cut X h i) (X.law.prod N) := .of_bound (cut_m X h mh i).aestronglyMeasurable 1 (Eventually.of_forall fun _ => cut_bd ..)
    rw [rep _ mg it]
    change (∫ x, X.error η ξ h x ∂X.law)≤∑ i, ∫ z, cut X h i z ∂X.law.prod N
    simp_rw [integral_prod _ (it _)]
    rw [←integral_finsetSum Finset.univ (fun i _ => (it i).integral_prod_left)]
    by_cases ii : Integrable (X.error η ξ h) X.law
    · exact integral_mono ii (integrable_finsetSum Finset.univ fun i _ => (it i).integral_prod_left) (pointwise X η ξ hp hq h mh)
    · rw [integral_undef ii]
      exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => integral_nonneg fun z => by unfold cut disagree; split <;> norm_num

/--
---
conclusion: Lax641446.ProjectionComparisons.realized
---
For each parent cell, record the two scores on their common local rows.
Draw the distinguished coordinate from the full absolute derivative
measure and all other noises independently. The common parent shift
cancels at a witness. Conditioning on the history and integrating the
parent gradient comparison bounds the expected sum of the errors.
-/
theorem realized (X : State b a n m Ω) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) (R : ℕ)
    (room : ∀ᵐ x ∂X.law, ∀ w, max |X.fine x w| |X.coarse x w|+η+ξ≤R) :
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)=(n+1:ℕ)*(15/(8*η)) ∧
      (∀ w, S.raw (fun A B => |A w-B w|)≤(n+1:ℕ)*(15/(8*η))*((∫ x, |X.fine x w-X.coarse x w| ∂X.law)+ξ)) ∧
      ∀ h : Score b → Bool, Measurable h → (∫ x, X.error η ξ h x ∂X.law)≤S.raw (fun A B => disagree (h A) (h B)) := by
  obtain ⟨V,_,rest⟩ := realized_raw X η ξ hp hq R room
  exact ⟨V,rest⟩

end
end Lax641446Proofs.ProjectionComparisons
