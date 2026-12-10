import Lax641446.CellComparisons
import Lax641446Proofs.NamedComparison
import Lax641446Proofs.VariationMeasure

namespace Lax641446Proofs.CellComparisons
open MeasureTheory Set Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ComparisonTemplates
open Lax641446.CellSmoothing Lax641446.FiniteWeights Lax641446.CellComparisons
open scoped Classical NNReal
noncomputable section
variable {b a n : ℕ} {Ω : Type} [MeasurableSpace Ω]
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

private theorem adjust_m (X : State b a n Ω) : Measurable (Function.uncurry X.adjust) := by
  apply measurable_pi_lambda
  intro w
  have ev : Measurable (fun z : Fin (n+1) × Vec (n+1) => z.2 z.1) := measurable_from_prod_countable_right fun i => measurable_pi_apply i
  exact (((measurable_pi_apply w).comp X.base_m).comp measurable_fst).add
    (ev.comp (((X.cell_m w).comp measurable_fst).prodMk measurable_snd))

private theorem ends_m (X : State b a n Ω) (i : Fin (n+1)) (side : Bool) : Measurable (X.ends i side) := by
  have ins := Lax641446Proofs.CellSmoothing.insert_m i
  cases side
  · exact (adjust_m X).comp (measurable_fst.prodMk (ins.comp measurable_snd))
  · exact (adjust_m X).comp (measurable_fst.prodMk (ins.comp ((measurable_fst.neg.prodMk measurable_snd).comp measurable_snd)))

private theorem bounded (X : State b a n Ω) (ξ : ℝ) (pos : 0<ξ) (i : Fin (n+1)) (R : ℕ)
    (room : ∀ᵐ x ∂X.law, ∀ w, |X.base x w|+ξ≤R) :
    ∀ᵐ z ∂X.measure ξ i, ∀ side w, |X.ends i side z w|≤R := by
  let μ := X.law.restrict (X.active i)
  let D := Lax641446.VariationMeasure.half ξ
  let N := Lax641446.CellSmoothing.law n ξ
  have p := X.prob
  have hd := Lax641446Proofs.VariationMeasure.half_law ξ pos
  have hn := Lax641446Proofs.CellSmoothing.product n ξ pos
  have d : IsFiniteMeasure D := hd.1
  have v : IsProbabilityMeasure N := hn.1
  have both : ∀ᵐ z ∂D.prod N, (0≤z.1 ∧ z.1≤ξ) ∧ ∀ t, |z.2 t|≤ξ :=
    ((Measure.quasiMeasurePreserving_fst (μ:=D) (ν:=N)).ae hd.2.1).and ((Measure.quasiMeasurePreserving_snd (μ:=D) (ν:=N)).ae hn.2.2)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=D.prod N)).ae (ae_restrict_of_ae room),
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=D.prod N)).ae both] with z hz h side w
  apply (abs_add_le ..).trans
  refine (add_le_add (le_refl _) ?_).trans (hz w)
  let j := X.cell z.1 w
  change |(i.insertNth (α:=fun _ => ℝ) (if side then -z.2.1 else z.2.1) z.2.2) j|≤ξ
  refine i.succAboveCases ?_ (fun k => ?_) j
  · cases side <;> simpa [Fin.insertNth_apply_same,abs_of_nonneg h.1.1] using h.1.2
  · simpa only [Fin.insertNth_apply_succAbove] using h.2 k

private def sample (X : State b a n Ω) (ξ : ℝ) (pos : 0<ξ) (i : Fin (n+1)) :
    Lax641446.NamedComparison.Sample b a (Ω × ℝ × Vec n) where
  law := X.measure ξ i
  finite := by
    have := X.prob
    have := (Lax641446Proofs.VariationMeasure.half_law ξ pos).1
    have := (Lax641446Proofs.CellSmoothing.product n ξ pos).1
    unfold State.measure; infer_instance
  names z _ := X.names z.1
  score := X.ends i
  names_m := (measurable_of_finite (fun l : Names b a => fun _ : Bool => l)).comp (X.names_m.comp measurable_fst)
  score_m := ends_m X i
  reads z side w v rows := by
    obtain ⟨base,cell⟩ := X.local_rows _ w v rows
    simp only [State.ends,State.adjust,base,cell]

private theorem mass (X : State b a n Ω) (ξ : ℝ) (pos : 0<ξ) (i : Fin (n+1)) :
    (X.measure ξ i).real univ ≤ 15/(8*ξ) := by
  have p := X.prob
  have hd := Lax641446Proofs.VariationMeasure.half_law ξ pos
  have d := hd.1
  have v := (Lax641446Proofs.CellSmoothing.product n ξ pos).1
  have m : X.law.real (X.active i)≤1 := (measureReal_mono (subset_univ _) : _ ≤ X.law.real univ).trans_eq probReal_univ
  calc
    (X.measure ξ i).real univ = X.law.real (X.active i)*(Lax641446.VariationMeasure.half ξ).real univ := by
      unfold State.measure
      rw [←univ_prod_univ,measureReal_prod_prod,measureReal_restrict_apply_univ]
      rw [←univ_prod_univ (α:=ℝ) (β:=Vec n),measureReal_prod_prod,probReal_univ (μ:=Lax641446.CellSmoothing.law n ξ),mul_one]
    _ ≤ _ := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right m (measureReal_nonneg : 0≤(Lax641446.VariationMeasure.half ξ).real univ)).trans (by rw [one_mul]; exact hd.2.2.1)

private theorem truth (X : State b a n Ω) (ξ : ℝ) (pos : 0<ξ) (i : Fin (n+1)) (w : Assignment b) :
    let d := fun z => |X.ends i false z w-X.ends i true z w|
    Integrable d (X.measure ξ i) ∧ (∫ z, d z ∂X.measure ξ i) = X.law.real ({x | X.cell x w=i} ∩ X.active i) := by
  let μ := X.law.restrict (X.active i)
  let D := Lax641446.VariationMeasure.half ξ
  let N := Lax641446.CellSmoothing.law n ξ
  have := X.prob
  have hd := Lax641446Proofs.VariationMeasure.half_law ξ pos
  have d : IsFiniteMeasure D := hd.1
  have npr : IsProbabilityMeasure N := (Lax641446Proofs.CellSmoothing.product n ξ pos).1
  have posA : ∀ᵐ z ∂D.prod N, 0≤z.1 ∧ z.1≤ξ := (Measure.quasiMeasurePreserving_fst (μ:=D) (ν:=N)).ae hd.2.1
  have rule (x : Ω) (t : ℝ) (v : Vec n) (ht : 0≤t) :
      |X.ends i false (x,t,v) w-X.ends i true (x,t,v) w|=if X.cell x w=i then 2*t else 0 := by
    unfold State.ends State.adjust
    simp only [Bool.false_eq_true,if_false,if_true,add_sub_add_left_eq_sub]
    refine i.succAboveCases ?_ (fun j => ?_) (X.cell x w)
    · simp [Fin.insertNth_apply_same,abs_of_nonneg ht,←two_mul]
    · simp [Fin.insertNth_apply_succAbove,Fin.succAbove_ne]
  have md := continuous_abs.measurable.comp ((((measurable_pi_apply w).comp (ends_m X i false))).sub ((measurable_pi_apply w).comp (ends_m X i true)))
  have integ : Integrable (fun z : Ω × ℝ × Vec n => |X.ends i false z w-X.ends i true z w|) (μ.prod (D.prod N)) := by
    apply Integrable.of_bound md.aestronglyMeasurable (2*ξ)
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=D.prod N)).ae posA] with z hz
    change ‖|X.ends i false (z.1,z.2.1,z.2.2) w-X.ends i true (z.1,z.2.1,z.2.2) w|‖≤2*ξ
    rw [rule _ _ _ hz.1]
    split <;> simp [abs_of_nonneg hz.1] <;> linarith [hz.2]
  refine ⟨integ,?_⟩
  change (∫ z : Ω × ℝ × Vec n, _ ∂μ.prod (D.prod N))=_
  rw [integral_prod _ integ]
  have each (x : Ω) : (∫ z : ℝ × Vec n, |X.ends i false (x,z) w-X.ends i true (x,z) w| ∂D.prod N) =
      if X.cell x w=i then 1 else 0 := by
    have eq : (fun z : ℝ × Vec n => |X.ends i false (x,z) w-X.ends i true (x,z) w|) =ᵐ[D.prod N]
        (fun z => if X.cell x w=i then 2*z.1 else 0) := posA.mono fun z hz => rule x z.1 z.2 hz.1
    rw [integral_congr_ae eq]
    by_cases c : X.cell x w=i
    · simp only [c,if_true]
      rw [integral_fun_fst (fun t => 2*t),probReal_univ,one_smul]
      exact hd.2.2.2
    · simp [c]
  simp_rw [each]
  have ms : MeasurableSet {x | X.cell x w=i} := measurableSet_eq_fun (X.cell_m w) measurable_const
  have ind := integral_indicator_one (μ:=μ) ms
  rw [measureReal_restrict_apply ms] at ind
  simpa only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using ind

private theorem color (u v : Bool) : |indicator u-indicator v|=disagree u v := by cases u <;> cases v <;> norm_num [Lax641446.FiniteWeights.indicator,disagree]

private theorem gradient (X : State b a n Ω) (ξ : ℝ) (pos : 0<ξ) (i : Fin (n+1)) (h : Score b → Bool) (mh : Measurable h) :
    let d := fun z => disagree (h (X.ends i false z)) (h (X.ends i true z))
    Integrable d (X.measure ξ i) ∧
    (∫ x in X.active i, |Lax641446.CellSmoothing.gradient ξ (fun v => indicator (h (X.adjust x v))) 0 i| ∂X.law) ≤ ∫ z, d z ∂X.measure ξ i := by
  let μ := X.law.restrict (X.active i)
  let N := (Lax641446.VariationMeasure.half ξ).prod (Lax641446.CellSmoothing.law n ξ)
  have := X.prob
  have := (Lax641446Proofs.VariationMeasure.half_law ξ pos).1
  have := (Lax641446Proofs.CellSmoothing.product n ξ pos).1
  let u := fun s => fun z => indicator (h (X.ends i s z))
  let g := fun z => u false z-u true z
  have mu s : Measurable (u s) := (measurable_of_finite indicator).comp (mh.comp (ends_m X i s))
  have mg : Measurable g := (mu false).sub (mu true)
  have id : Integrable g (μ.prod N) := by
    apply Integrable.of_bound mg.aestronglyMeasurable 1
    filter_upwards with z
    change |indicator (h (X.ends i false z))-indicator (h (X.ends i true z))|≤1
    rw [color]; unfold disagree; split <;> norm_num
  have obs : (fun z => disagree (h (X.ends i false z)) (h (X.ends i true z))) = fun z => |g z| := funext fun z => (color _ _).symm
  have eq (x : Ω) : Lax641446.CellSmoothing.gradient ξ (fun v => indicator (h (X.adjust x v))) 0 i = ∫ z, g (x,z) ∂N :=
    Lax641446Proofs.VariationMeasure.signed_slice ξ pos i _ ((measurable_of_finite indicator).comp
      (mh.comp ((adjust_m X).comp (measurable_const.prodMk measurable_id)))) 1
        (fun v => by cases h (X.adjust x v) <;> norm_num [Lax641446.FiniteWeights.indicator])
  dsimp only
  rw [obs]
  refine ⟨id.abs,?_⟩
  simp_rw [eq]
  change (∫ x, |∫ z, g (x,z) ∂N| ∂μ) ≤ ∫ z, |g z| ∂μ.prod N
  rw [integral_prod _ id.abs]
  exact integral_mono id.integral_prod_left.abs id.abs.integral_prod_left (fun _ => abs_integral_le_integral_abs)

/--
---
conclusion: Lax641446.CellComparisons.realized
---
For each coordinate restrict the history law to the event that the
coordinate is active, then sample its two opposite endpoints with the
positive derivative measure. Both endpoints read the same local list.
The two scores differ at a witness only in its own coordinate. The
coordinate derivative of a Boolean lookup is the signed endpoint
difference, whose absolute value is bounded by their disagreement.
-/
theorem realized (X : State b a n Ω) (ξ : ℝ) (pos : 0<ξ) (R : ℕ) (room : ∀ᵐ x ∂X.law, ∀ w, |X.base x w|+ξ≤R) :
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)≤(n+1:ℕ)*(15/(8*ξ)) ∧
    (∀ g : Score b → Score b → ℝ, Measurable (Function.uncurry g) →
      (∀ i, Integrable (fun z => g (X.ends i false z) (X.ends i true z)) (X.measure ξ i)) →
      S.raw g = ∑ i, ∫ z, g (X.ends i false z) (X.ends i true z) ∂X.measure ξ i) ∧
    (∀ w, S.raw (fun A B => |A w-B w|)=X.law.real {x | x∈X.active (X.cell x w)}) ∧
    ∀ h : Score b → Bool, Measurable h → X.variation ξ h ≤ S.raw (fun A B => disagree (h A) (h B)) := by
  let V i := Lax641446.NamedComparison.scheme (sample X ξ pos i) 1
  have data i := Lax641446Proofs.NamedComparison.support (sample X ξ pos i) 1 R (bounded X ξ pos i R room)
  let U := combine (Nat.succ_pos n) V
  have rep (g : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry g))
      (integ : ∀ i, Integrable (fun z => g (X.ends i false z) (X.ends i true z)) (X.measure ξ i)) :
      U.raw g = ∑ i, ∫ z, g (X.ends i false z) (X.ends i true z) ∂X.measure ξ i := by
    rw [Lax641446Proofs.ComparisonTemplates.sum _ _ g mg]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [V,sample,NNReal.coe_one,one_mul] using Lax641446Proofs.NamedComparison.raw (sample X ξ pos i) 1 g mg (integ i)
  have := X.prob
  refine ⟨U,Lax641446Proofs.ComparisonTemplates.bounded_sum _ V R (fun i => (data i).1),?_,rep,?_,?_⟩
  · rw [Lax641446Proofs.ComparisonTemplates.sum _ _ _ measurable_const]
    have le (i) : (V i).raw (fun _ _ => 1)≤15/(8*ξ) := (data i).2.1.trans_le (by simpa only [sample,NNReal.coe_one,one_mul] using mass X ξ pos i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le i)
  · intro w
    let ev (i : Fin (n+1)) := {x | X.cell x w=i} ∩ X.active i
    have ms i : MeasurableSet (ev i) := (measurableSet_eq_fun (X.cell_m w) measurable_const).inter (X.active_m i)
    have disj : Pairwise (Function.onFun Disjoint ev) := fun i j ne => Set.disjoint_left.mpr (fun _ hi hj => ne (hi.1.symm.trans hj.1))
    have all : (⋃ i, ev i)={x | x∈X.active (X.cell x w)} := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        change x ∈ X.active (X.cell x w)
        rw [show X.cell x w=i from hi.1]; exact hi.2
      · intro hx; exact Set.mem_iUnion.mpr ⟨X.cell x w,rfl,hx⟩
    rw [rep (fun A B => |A w-B w|) (continuous_abs.measurable.comp (((measurable_pi_apply w).comp measurable_fst).sub ((measurable_pi_apply w).comp measurable_snd))) (fun i => (truth X ξ pos i w).1)]
    simp_rw [(truth X ξ pos _ w).2]
    exact (measureReal_iUnion_fintype disj ms).symm.trans (congrArg X.law.real all)
  · intro h mh
    have mg : Measurable (Function.uncurry (fun A B : Score b => disagree (h A) (h B))) :=
      (measurable_of_finite (Function.uncurry disagree)).comp ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd))
    rw [rep _ mg (fun i => (gradient X ξ pos i h mh).1)]
    exact Finset.sum_le_sum fun i _ => (gradient X ξ pos i h mh).2

end
end Lax641446Proofs.CellComparisons
