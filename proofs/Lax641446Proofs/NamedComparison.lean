import Lax641446.NamedComparison
import Lax641446Proofs.ComparisonTemplates

namespace Lax641446Proofs.NamedComparison
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ComparisonTemplates Lax641446.NamedComparison
open scoped Classical ENNReal NNReal
noncomputable section
variable {b a : ℕ} {Ω : Type} [MeasurableSpace Ω]

private theorem vm (X : Sample b a Ω) : Measurable X.vector := by
  apply measurable_pi_lambda
  intro i
  let r := (Fintype.equivFin (Rows a)).symm i
  let w := fun l : Lists b a => assignment (l r.1) r.2
  have mw : Measurable (fun x => w (X.names x)) := (measurable_of_finite w).comp X.names_m
  let eval (y : Cube b × Score b) := y.2 y.1
  have me : Measurable eval := measurable_from_prod_countable_right (fun v => measurable_pi_apply v)
  exact me.comp (mw.prodMk (X.score_m r.1))

private theorem part_m (X : Sample b a Ω) (i) : MeasurableSet (X.part i) :=
  measurableSet_eq_fun ((measurable_of_finite (Fintype.equivFin (Lists b a))).comp X.names_m) measurable_const

private theorem read (X : Sample b a Ω) (W : ℝ≥0) (i) (x : Ω) (hx : x∈X.part i) (side) :
    (scheme X W).score side i (X.vector x)=X.score side x := by
  have key : (Fintype.equivFin (Lists b a)).symm i=X.names x := by rw [←(show X.code x=i from hx)]; exact Equiv.symm_apply_apply _ _
  funext w
  change X.vector x (Fintype.equivFin (Rows a) (side,restrictBits (((Fintype.equivFin (Lists b a)).symm i) side) w)) = _
  rw [key]
  simp only [Sample.vector,Equiv.symm_apply_apply]
  apply X.reads
  have ex : ∃ v, restrictBits (X.names x side) v=restrictBits (X.names x side) w := ⟨w,rfl⟩
  unfold assignment
  rw [dif_pos ex]
  exact ex.choose_spec

private theorem parts (X : Sample b a Ω) : (∑ i, X.law.restrict (X.part i))=X.law := by
  have dis : Pairwise (Function.onFun Disjoint X.part) := by
    intro i j h
    exact Set.disjoint_left.mpr fun x hi hj => h ((show X.code x=i from hi).symm.trans hj)
  have union : (⋃ i, X.part i)=Set.univ := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨X.code x,rfl⟩
  rw [←Measure.sum_fintype,←Measure.restrict_iUnion dis (part_m X),union,Measure.restrict_univ]

/--
---
conclusion: Lax641446.NamedComparison.raw
---
Integrate the two local tables over a fixed list pair. On this event
the reconstructed scores agree at every assignment. The equal outer
seed weights cancel the rescaling of the measures. Their finite sum
is the original measure on all sampled list pairs.
-/
theorem raw (X : Sample b a Ω) (W : ℝ≥0) (G : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry G))
    (hi : Integrable (fun x => G (X.score false x) (X.score true x)) X.law) :
    (scheme X W).raw G = W*∫ x, G (X.score false x) (X.score true x) ∂X.law := by
  let N := Fintype.card (Lists b a)
  let U := scheme X W
  let v := fun x => G (X.score false x) (X.score true x)
  have split : (∑ i, ∫ x, v x ∂X.law.restrict (X.part i)) = ∫ x, v x ∂X.law := by
    rw [←integral_finsetSum_measure (fun i _ => hi.restrict (s:=X.part i)),parts]
  have term (i : Fin N) : (U.weight i:ℝ)*(∫ x, G (U.score false i x) (U.score true i x) ∂U.law (U.pattern i)) =
      W*∫ x, v x ∂X.law.restrict (X.part i) := by
    let g := fun t => G (U.score false i t) (U.score true i t)
    have m (side) : Measurable (U.score side i) := measurable_pi_lambda _ fun _ => U.measurable _ _ _
    have obs : Measurable g := mg.comp ((m false).prodMk (m true))
    change ((1/(N:ℚ):ℚ):ℝ)*(∫ x, g x ∂((N:ℝ≥0∞)*W) • (X.law.restrict (X.part i)).map X.vector)=_
    rw [integral_smul_measure,integral_map (vm X).aemeasurable obs.aestronglyMeasurable]
    have eq : (∫ x, g (X.vector x) ∂X.law.restrict (X.part i)) = ∫ x, v x ∂X.law.restrict (X.part i) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=X.law) (part_m X i)] with x hx
      exact congrArg₂ G (read X W i x hx false) (read X W i x hx true)
    rw [eq]
    have ne : (N:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.coe_toReal,smul_eq_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    field_simp
  calc
    U.raw G = ∑ i, W*∫ x, v x ∂X.law.restrict (X.part i) := Finset.sum_congr rfl (fun i _ => term i)
    _ = _ := by rw [←Finset.mul_sum,split]

/--
---
conclusion: Lax641446.NamedComparison.support
---
The numerical tables inherit the bound on the event defining their
list pair. The constant observable gives the total comparison mass.
Counting both lists and the two rows of the numerical table gives
the number of outer seeds and the common numerical dimension.
-/
theorem support (X : Sample b a Ω) (W : ℝ≥0) (R : ℕ) (bound : ∀ᵐ x ∂X.law, ∀ side w, |X.score side x w|≤R) :
    (scheme X W).bounded R ∧ (scheme X W).raw (fun _ _ => 1) = W*X.law.real Set.univ ∧
      (scheme X W).seeds = (b+1)^(2*a) ∧ (scheme X W).dimension=2*2^a := by
  have := X.finite
  let U := scheme X W
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have m (side) (w : Assignment b) : Measurable (fun v => U.score side i v w) := U.measurable _ _ _
    have ms : MeasurableSet {v | ∀ side w, |U.score side i v w|≤R} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun side => MeasurableSet.iInter fun w => measurableSet_le (continuous_abs.measurable.comp (m side w)) measurable_const
    apply Measure.ae_smul_measure
    apply (ae_map_iff (vm X).aemeasurable ms).2
    filter_upwards [ae_restrict_mem (μ:=X.law) (part_m X i),ae_mono Measure.restrict_le_self bound] with x hx hb
    intro side w
    rw [read X W i x hx side]; exact hb side w
  · rw [Lax641446.NamedComparison.raw X W _ measurable_const (integrable_const _)]
    simp
  · simp [scheme,Lists,Names,←pow_mul,Nat.mul_comm]
  · simp [scheme,Rows,Cube]

end
end Lax641446Proofs.NamedComparison
