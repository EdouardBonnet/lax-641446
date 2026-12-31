import Lax641446.ScoreMarginals
import Lax641446Proofs.ScoreErasureProduct

namespace Lax641446Proofs.ScoreMarginals
open MeasureTheory Set Filter Lax641446.ScoreMarginals
open Lax641446Proofs.ScoreErasureProduct
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
variable (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]


omit [Fintype ι] in
theorem measurable_splice (s : Finset ι) : Measurable (fun z : ((i : ι) → X i) × ((i : ι) → X i) => splice s z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ s
  · simpa only [splice,if_pos hi,Function.comp_def] using (measurable_pi_apply i).comp (measurable_fst (β := ((i : ι) → X i)))
  · simpa only [splice,if_neg hi,Function.comp_def] using (measurable_pi_apply i).comp (measurable_snd (α := ((i : ι) → X i)))

private theorem preserves (s : Finset ι) :
    MeasurePreserving (fun z : ((i : ι) → X i) × ((i : ι) → X i) => splice s z.1 z.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_splice s,(Measure.pi_eq (fun E mE => ?_)).symm⟩
  rw [Measure.map_apply (measurable_splice s) (MeasurableSet.univ_pi mE)]
  let A (i) := if i ∈ s then E i else univ
  let D (i) := if i ∈ s then univ else E i
  have sets : (fun z : ((i : ι) → X i) × ((i : ι) → X i) => splice s z.1 z.2) ⁻¹' univ.pi E = (univ.pi A) ×ˢ (univ.pi D) := by
    ext z
    change splice s z.1 z.2 ∈ univ.pi E ↔ z.1 ∈ univ.pi A ∧ z.2 ∈ univ.pi D
    simp only [mem_univ_pi]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases hi : i ∈ s <;> simp_all [A,D,splice]
    · rintro ⟨l,r⟩ i
      by_cases hi : i ∈ s
      · simpa only [splice,hi,if_true,A] using l i
      · simpa only [splice,hi,if_false,D] using r i
  rw [sets,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [A,D,hi]

theorem regular_reveal (s : Finset ι) {f : ((i : ι) → X i) → ℝ} (hf : Regular f) : Regular (reveal μ s f) := by
  obtain ⟨mf,C,cap⟩ := hf
  have m := mf.comp (measurable_splice s)
  refine ⟨m.stronglyMeasurable.integral_prod_right'.measurable,C,fun x => ?_⟩
  exact (norm_integral_le_of_norm_le_const (μ := Measure.pi μ) (f := fun y => f (splice s x y))
    (C := C) (Eventually.of_forall fun _ => cap _)).trans (by simp)

omit [Fintype ι] [∀ i, MeasurableSpace (X i)] in
private theorem splice_twice (s t : Finset ι) (x y z : ((i : ι) → X i)) :
    splice t (splice s x y) z = splice (s ∩ t) x (splice t y z) := by
  funext i
  by_cases hi : i ∈ s <;> by_cases ht : i ∈ t <;> simp [splice,hi,ht]

/--
---
conclusion: Lax641446.ScoreMarginals.commute
---
Two successive resamplings retain just the coordinates in both
revealed sets. The intervening splice of two independent product
samples has the original joint law.
-/
theorem commute (s t : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) : reveal μ s (reveal μ t f) = reveal μ (s ∩ t) f := by
  funext x
  let g (y : ((i : ι) → X i)) := f (splice (s ∩ t) x y)
  have mg : Measurable g := mf.comp ((measurable_splice _).comp (measurable_const.prodMk measurable_id))
  let H (z : ((i : ι) → X i) × ((i : ι) → X i)) := g (splice t z.1 z.2)
  have hH : Regular H := ⟨mg.comp (measurable_splice t),C,fun _ => cap _⟩
  have law := preserves μ t
  change (∫ y, ∫ z, f (splice t (splice s x y) z) ∂Measure.pi μ ∂Measure.pi μ) = _
  simp only [splice_twice]
  change (∫ y, ∫ z, H (y,z) ∂Measure.pi μ ∂Measure.pi μ) = ∫ y, g y ∂Measure.pi μ
  rw [← integral_prod H (hH.integrable _)]
  simpa only [law.map_eq] using (integral_map (μ := (Measure.pi μ).prod (Measure.pi μ)) (f := g)
    law.measurable.aemeasurable mg.aestronglyMeasurable).symm

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem parts (f : ((i : ι) → X i) → ℝ) (s : Finset ι) (x : ((i : ι) → X i)) :
    component μ f s x = reveal μ s f x - ∑ t ∈ s.powerset.erase s, component μ f t x := by
  rw [component]
  exact congrArg (fun z => reveal μ s f x - z)
    (Finset.sum_coe_sort (s.powerset.erase s) (fun t => component μ f t x))

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem decompose (f : ((i : ι) → X i) → ℝ) (s : Finset ι) (x : ((i : ι) → X i)) :
    reveal μ s f x = ∑ t ∈ s.powerset, component μ f t x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl s))]
  linarith only [parts μ f s x]

omit [Fintype ι] in
private theorem proper {s t : Finset ι} (h : t ∈ s.powerset.erase s) : t ⊂ s :=
  Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1⟩

theorem reg_sum {A Ω : Type} [MeasurableSpace Ω] (s : Finset A) (f : A → Ω → ℝ)
    (h : ∀ t ∈ s, Regular (f t)) : Regular (fun x => ∑ t ∈ s, f t x) := by
  classical
  choose! C cap using fun t (ht : t ∈ s) => (h t ht).2
  refine ⟨Finset.measurable_fun_sum _ (fun t ht => (h t ht).1),∑ t ∈ s, C t,fun x => ?_⟩
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun t ht => cap t ht x)

theorem regular_component {f : ((i : ι) → X i) → ℝ} (hf : Regular f) (s : Finset ι) : Regular (component μ f s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [funext (parts μ f s)]
    exact (regular_reveal μ s hf).sub (reg_sum _ _ (fun t ht => ih t (proper ht)))

private theorem forecast (s q : Finset ι) (f : ((i : ι) → X i) → ℝ) (hf : Regular f) (x : ((i : ι) → X i)) :
    reveal μ s (component μ f q) x = reveal μ (s ∩ q) f x -
      ∑ t ∈ q.powerset.erase q, reveal μ s (component μ f t) x := by
  let a := q.powerset.erase q
  have ms : Measurable (splice s x) := (measurable_splice s).comp (measurable_const.prodMk measurable_id)
  have rg t := (regular_component μ hf t).comp ms
  obtain ⟨C,cap⟩ := hf.2
  rw [← Lax641446.ScoreMarginals.commute μ s q f hf.1 C cap]
  change (∫ y, component μ f q (splice s x y) ∂Measure.pi μ) = _
  simp_rw [parts μ f q]
  rw [integral_sub (((regular_reveal μ q hf).comp ms).integrable _)
    ((reg_sum a _ (fun t _ => rg t)).integrable _)]
  rw [integral_finsetSum a (f := fun t y => component μ f t (splice s x y)) (fun t _ => (rg t).integrable _)]
  rfl

/--
---
conclusion: Lax641446.ScoreMarginals.projection
---
Induct on the active set. Subtracting the projected proper subsets
leaves the same component when every active coordinate is retained.
Otherwise those surviving subsets exhaust the intersection.
-/
theorem projection (s t : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) (x : ((i : ι) → X i)) :
    reveal μ s (component μ f t) x = if t ⊆ s then component μ f t x else 0 := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rw [forecast μ s t f ⟨mf,C,cap⟩ x]
    have eq := Finset.sum_congr (s₁ := t.powerset.erase t) rfl (fun u hu => ih u (proper hu))
    rw [eq,←Finset.sum_filter]
    by_cases contained : t ⊆ s
    · have inter : s ∩ t = t := Finset.inter_eq_right.mpr contained
      have all : (t.powerset.erase t).filter (· ⊆ s) = t.powerset.erase t :=
        Finset.filter_true_of_mem fun u hu => (Finset.mem_powerset.mp (Finset.mem_erase.mp hu).2).trans contained
      rw [if_pos contained,inter,all,parts μ f t]
    · have keep : (t.powerset.erase t).filter (· ⊆ s) = (s ∩ t).powerset := by
        ext u
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_powerset,Finset.subset_inter_iff]
        constructor
        · rintro ⟨⟨_,ut⟩,us⟩; exact ⟨us,ut⟩
        · rintro ⟨us,ut⟩
          exact ⟨⟨fun eq => contained (eq ▸ us),ut⟩,us⟩
      rw [if_neg contained,keep,←decompose,sub_self]

theorem expectation (s : Finset ι) {g : ((i : ι) → X i) → ℝ} (hg : Regular g) :
    (∫ x, reveal μ s g x ∂Measure.pi μ) = ∫ x, g x ∂Measure.pi μ := by
  let H (z : ((i : ι) → X i) × ((i : ι) → X i)) := g (splice s z.1 z.2)
  have reg : Regular H := hg.comp (measurable_splice s)
  change (∫ x, ∫ y, H (x,y) ∂Measure.pi μ ∂Measure.pi μ) = _
  rw [← integral_prod H (reg.integrable _)]
  have law := preserves μ s
  simpa only [law.map_eq] using (integral_map (μ := (Measure.pi μ).prod (Measure.pi μ)) (f := g)
    law.measurable.aemeasurable hg.1.aestronglyMeasurable).symm

theorem fixed (s : Finset ι) {f : ((i : ι) → X i) → ℝ} (hf : Regular f) (x y : (i : ι) → X i) :
    component μ f s (splice s x y) = component μ f s x := by
  obtain ⟨mf,C,cap⟩ := hf
  have retain z := Lax641446.ScoreMarginals.projection μ s s f mf C cap z
  simp only [Finset.Subset.refl,if_true] at retain
  rw [←retain (splice s x y),←retain x]
  unfold reveal
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (component μ f s)
  funext i
  by_cases hi : i ∈ s <;> simp [splice,hi]

private theorem regular_mul {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x*g x) := by
  obtain ⟨mf,C,cf⟩ := hf
  obtain ⟨mg,D,cg⟩ := hg
  refine ⟨mf.mul mg,C*D,fun x => (abs_mul _ _).le.trans ?_⟩
  exact mul_le_mul (cf x) (cg x) (abs_nonneg _) ((abs_nonneg _).trans (cf x))

/--
---
conclusion: Lax641446.ScoreMarginals.orthogonal
---
After revealing one active set its own component is fixed. A second
component containing an unrevealed coordinate averages to zero. This
gives zero inner product for every pair of distinct components.
-/
theorem orthogonal (s t : Finset ι) (different : s ≠ t) (f : ((i : ι) → X i) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, component μ f s x*component μ f t x ∂Measure.pi μ) = 0 := by
  have hf : Regular f := ⟨mf,C,cap⟩
  have vanishes (a b : Finset ι) (h : ¬b ⊆ a) :
      (∫ x, component μ f a x*component μ f b x ∂Measure.pi μ) = 0 := by
    rw [←expectation μ a (regular_mul (regular_component μ hf a) (regular_component μ hf b))]
    have each x : reveal μ a (fun z => component μ f a z*component μ f b z) x = 0 := by
      change (∫ y, component μ f a (splice a x y)*component μ f b (splice a x y) ∂Measure.pi μ) = 0
      simp_rw [fixed μ a hf]
      rw [integral_const_mul]
      change component μ f a x*reveal μ a (component μ f b) x = 0
      rw [Lax641446.ScoreMarginals.projection μ a b f mf C cap x,if_neg h,mul_zero]
    simp only [each,integral_zero]
  by_cases ht : t ⊆ s
  · simp_rw [mul_comm (component μ f s _) (component μ f t _)]
    exact vanishes t s fun hs => different (Finset.Subset.antisymm hs ht)
  · exact vanishes s t ht

/--
---
conclusion: Lax641446.ScoreMarginals.energy
---
Expand the square of the revealed observable into a finite double sum.
Orthogonality removes every cross term, leaving exactly the squared
components supported on subsets of the revealed coordinates.
-/
theorem energy (s : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, (reveal μ s f x)^2 ∂Measure.pi μ) =
      ∑ t ∈ s.powerset, ∫ x, (component μ f t x)^2 ∂Measure.pi μ := by
  let E (t u : Finset ι) (x : (i : ι) → X i) := component μ f t x*component μ f u x
  have prod (t u) : Regular (E t u) :=
    regular_mul (regular_component μ ⟨mf,C,cap⟩ t) (regular_component μ ⟨mf,C,cap⟩ u)
  calc
    _ = ∫ x, ∑ t ∈ s.powerset, ∑ u ∈ s.powerset, E t u x ∂Measure.pi μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [decompose μ f s x,pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum,E]
    _ = ∑ t ∈ s.powerset, ∑ u ∈ s.powerset, ∫ x, E t u x ∂Measure.pi μ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro t _
        exact integral_finsetSum _ (fun u _ => (prod t u).integrable _)
      · exact fun t _ => (reg_sum _ (E t) fun u _ => prod t u).integrable _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t h
      rw [Finset.sum_eq_single_of_mem t h (fun u _ hu => Lax641446.ScoreMarginals.orthogonal μ t u hu.symm f mf C cap)]
      simp only [pow_two]

private theorem square_difference {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → ℝ) (hf : Regular f) (hg : Regular g) :
    (∫ x, (f x-g x)^2 ∂P) = (∫ x, (f x)^2 ∂P)-2*(∫ x, f x*g x ∂P)+(∫ x, (g x)^2 ∂P) := by
  have id x : (f x-g x)^2 = (f x)^2-2*(f x*g x)+(g x)^2 := by ring
  simp only [id]
  have cross := (regular_mul hf hg).scale 2
  rw [integral_add ((hf.sq.sub cross).integrable P) (hg.sq.integrable P),
    integral_sub (hf.sq.integrable P) (cross.integrable P),integral_const_mul]

private theorem product_reveal (s : Finset ι) {f g : ((i : ι) → X i) → ℝ} (hf : Regular f) (hg : Regular g) :
    (∫ x, f x*reveal μ s g x ∂Measure.pi μ) = ∫ x, reveal μ s f x*reveal μ s g x ∂Measure.pi μ := by
  rw [← expectation μ s (regular_mul hf (regular_reveal μ s hg))]
  apply integral_congr_ae
  filter_upwards with x
  have fixed (y : (i : ι) → X i) : reveal μ s g (splice s x y) = reveal μ s g x := by
    unfold reveal
    apply integral_congr_ae
    filter_upwards with z
    apply congrArg g
    funext i
    by_cases hi : i ∈ s <;> simp [splice,hi]
  change (∫ y, f (splice s x y)*reveal μ s g (splice s x y) ∂Measure.pi μ) = _
  simp only [fixed]
  exact integral_mul_const (reveal μ s g x) (fun y => f (splice s x y))

/--
---
conclusion: Lax641446.ScoreMarginals.distance
---
Replacing every unrevealed coordinate by a fresh independent copy
preserves the distribution. The cross moment of the original and
resampled values is the squared moment of the revealed average.
-/
theorem distance (s : Finset ι) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, ∫ y, (f x-f (splice s x y))^2 ∂Measure.pi μ ∂Measure.pi μ) =
      2*((∫ x, (f x)^2 ∂Measure.pi μ)-(∫ x, (reveal μ s f x)^2 ∂Measure.pi μ)) := by
  let Q := Measure.pi μ
  let a (z : ((i : ι) → X i) × ((i : ι) → X i)) := f z.1
  let b (z : ((i : ι) → X i) × ((i : ι) → X i)) := f (splice s z.1 z.2)
  have h : Regular f := ⟨mf,C,cap⟩
  have ra : Regular a := h.comp measurable_fst
  have rb : Regular b := h.comp (measurable_splice s)
  have same {v : ((i : ι) → X i) × ((i : ι) → X i) → ((i : ι) → X i)} (law : MeasurePreserving v (Q.prod Q) Q) :
      (∫ z, (f (v z))^2 ∂Q.prod Q) = ∫ x, (f x)^2 ∂Q := by
    simpa only [law.map_eq] using (integral_map (μ := Q.prod Q) (f := fun y => (f y)^2)
      law.measurable.aemeasurable (mf.pow_const 2).aestronglyMeasurable).symm
  have cross : (∫ z, a z*b z ∂Q.prod Q) = ∫ x, (reveal μ s f x)^2 ∂Q := by
    rw [integral_prod _ ((regular_mul ra rb).integrable _)]
    change (∫ x, ∫ y, f x*f (splice s x y) ∂Q ∂Q) = _
    simp_rw [integral_const_mul]
    calc
      _ = ∫ x, reveal μ s f x*reveal μ s f x ∂Q := product_reveal μ s h h
      _ = _ := by simp only [pow_two]
  rw [← integral_prod (fun z => (a z-b z)^2) ((ra.sub rb).sq.integrable _),square_difference _ _ _ ra rb,
    same measurePreserving_fst,same (preserves μ s),cross]
  ring

/--
---
conclusion: Lax641446.ScoreMarginals.increment
---
For nested revealed sets the cross moment is the squared moment of
the smaller projection. Expanding the squared difference leaves the
difference of the two revealed energies.
-/
theorem increment (s t : Finset ι) (subset : s ⊆ t) (f : ((i : ι) → X i) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, (reveal μ t f x-reveal μ s f x)^2 ∂Measure.pi μ) =
      (∫ x, (reveal μ t f x)^2 ∂Measure.pi μ)-(∫ x, (reveal μ s f x)^2 ∂Measure.pi μ) := by
  have h : Regular f := ⟨mf,C,cap⟩
  rw [square_difference _ _ _ (regular_reveal μ t h) (regular_reveal μ s h),
    product_reveal μ s (regular_reveal μ t h) h,Lax641446.ScoreMarginals.commute μ s t f mf C cap,Finset.inter_eq_left.mpr subset]
  simp only [pow_two]
  ring

end
end Lax641446Proofs.ScoreMarginals
