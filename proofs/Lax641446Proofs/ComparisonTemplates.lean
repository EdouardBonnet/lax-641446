import Lax641446.ComparisonTemplates
import Lax641446Proofs.ScoreKeys
import Lax641446Proofs.FormulaDemand

namespace Lax641446Proofs.ComparisonTemplates
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.NumericalExperiments
open Lax641446.ComparisonTemplates
open scoped Classical ENNReal
noncomputable section

private theorem score_m {b a : ℕ} (U : Scheme b a) (side : Bool) (s : Fin U.seeds) :
    Measurable (U.score side s) :=
  measurable_pi_lambda _ fun _ => U.measurable _ _ _

/--
---
conclusion: Lax641446.ComparisonTemplates.joint_keys
---
The same numerical draw produces both tables. Reading its two rows
at their respective bit names agrees pointwise with rounding each score.
-/
theorem joint_keys {b k : ℕ} (C : Coding b k) (U : Scheme b C.arity) (s : Fin U.seeds) (v : Fin U.dimension → ℝ) :
    finProdFinEquiv (C.round (U.score false s v),C.round (U.score true s v)) = (template C U).result s v := by
  change finProdFinEquiv _ = finProdFinEquiv _
  apply congrArg finProdFinEquiv
  apply Prod.ext
  all_goals
    apply congrArg C.number
    apply Subtype.ext
    funext w
    simp [template,index,evaluate]
    exact Lax641446Proofs.ScoreKeys.round_local _ _ _ _ _

/--
---
conclusion: Lax641446.ComparisonTemplates.support
---
Each table entry is measurable and its names are fixed by the seed.
The common radius bounds the difference integrably under each finite
numerical measure.
-/
theorem support {b k : ℕ} (C : Coding b k) (U : Scheme b C.arity) (bound : U.bounded C.radius) :
    (∀ side s, Measurable (U.score side s)) ∧
    (∀ s, ∀ᵐ v ∂U.law (U.pattern s), C.Local (U.score false s v) ∧ C.Local (U.score true s v)) ∧
    ∀ s w, Integrable (fun v => |U.score false s v w-U.score true s v w|) (U.law (U.pattern s)) := by
  refine ⟨score_m U,?_,?_⟩
  · intro s
    filter_upwards [bound s] with v hv
    have local' (side) : C.Local (U.score side s v) := ⟨⟨_,_,rfl⟩,hv side⟩
    exact ⟨local' false,local' true⟩
  · intro s w
    have := U.finite (U.pattern s)
    have m (side) : Measurable (fun v => U.score side s v w) := (measurable_pi_apply w).comp (score_m U side s)
    apply Integrable.of_bound (continuous_abs.measurable.comp ((m false).sub (m true))).aestronglyMeasurable (2*C.radius)
    filter_upwards [bound s] with v hv
    change ‖|U.score false s v w-U.score true s v w|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (by linarith [hv false w,hv true w])

private theorem embed_m {n d : ℕ} : Measurable (embed (n:=n) (d:=d)) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i.val<n
  · simp only [embed,dif_pos h]
    exact measurable_pi_apply (⟨i.val,h⟩ : Fin n)
  · simp only [embed,dif_neg h]
    exact measurable_const

private theorem restrict_embed {n d : ℕ} (h : n≤d) (x : Fin n → ℝ) : restrict h (embed x)=x := by
  funext i
  simp [restrict,embed,i.isLt]

private theorem combined_score {b a m : ℕ} (hm : 0<m) (U : Fin m → Scheme b a) (side : Bool)
    (i : Fin (Fintype.card (Seeds U))) (v : Fin (dimension U) → ℝ) :
    let s := (Fintype.equivFin (Seeds U)).symm i
    (combine hm U).score side i v = (U s.1).score side s.2 (restrict (fits U s.1) v) := by
  let s := (Fintype.equivFin (Seeds U)).symm i
  let t : Patterns U := ⟨s.1,(U s.1).pattern s.2⟩
  funext w
  change componentEntry U ((Fintype.equivFin (Patterns U)).symm (Fintype.equivFin _ t)) side v _ = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem combined_law {b a m : ℕ} (hm : 0<m) (U : Fin m → Scheme b a)
    (i : Fin (Fintype.card (Seeds U))) :
    let s := (Fintype.equivFin (Seeds U)).symm i
    (combine hm U).law ((combine hm U).pattern i) = componentLaw U ⟨s.1,(U s.1).pattern s.2⟩ := by
  let s := (Fintype.equivFin (Seeds U)).symm i
  let t : Patterns U := ⟨s.1,(U s.1).pattern s.2⟩
  exact congrArg (componentLaw U) ((Fintype.equivFin (Patterns U)).symm_apply_apply t)

private theorem pair_integral {b a m : ℕ} (U : Fin m → Scheme b a)
    (s : Seeds U) (G : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry G)) :
    (∫ v, G ((U s.1).score false s.2 (restrict (fits U s.1) v)) ((U s.1).score true s.2 (restrict (fits U s.1) v))
      ∂(m:ℝ≥0∞) • (((U s.1).law ((U s.1).pattern s.2)).map (embed (d:=dimension U)))) =
      (m:ℝ) * ∫ x, G ((U s.1).score false s.2 x) ((U s.1).score true s.2 x) ∂(U s.1).law ((U s.1).pattern s.2) := by
  have mr : Measurable (restrict (fits U s.1)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have obs : Measurable (fun v => G ((U s.1).score false s.2 (restrict (fits U s.1) v)) ((U s.1).score true s.2 (restrict (fits U s.1) v))) := mg.comp (((score_m _ false s.2).comp mr).prodMk ((score_m _ true s.2).comp mr))
  rw [integral_smul_measure,integral_map embed_m.aemeasurable obs.aestronglyMeasurable]
  simp [restrict_embed]

/--
---
conclusion: Lax641446.ComparisonTemplates.sum
---
Reindex the uniform outer seed by its component and its original seed.
The padded vector restricts back to the original numerical vector.
Multiplying the measure by the component count cancels the outer probability.
-/
theorem sum {b a m : ℕ} (hm : 0<m) (U : Fin m → Scheme b a) (G : Score b → Score b → ℝ)
    (mg : Measurable (Function.uncurry G)) :
    (combine hm U).raw G = ∑ j, (U j).raw G := by
  let e := (Fintype.equivFin (Seeds U)).symm
  let I (s : Seeds U) := ∫ x, G ((U s.1).score false s.2 x) ((U s.1).score true s.2 x) ∂(U s.1).law ((U s.1).pattern s.2)
  have atSeed (i : Fin (Fintype.card (Seeds U))) :
      ∫ v, G ((combine hm U).score false i v) ((combine hm U).score true i v) ∂(combine hm U).law ((combine hm U).pattern i) = m*I (e i) := by
    rw [combined_law hm U i]
    have eq (side) : (combine hm U).score side i = fun v => (U (e i).1).score side (e i).2 (restrict (fits U (e i).1) v) := funext (combined_score hm U side i)
    rw [eq false,eq true]
    exact pair_integral U (e i) G mg
  have nm : (m:ℝ)≠0 := by positivity
  have weight (i : Fin (Fintype.card (Seeds U))) : ((combine hm U).weight i:ℝ)*(m*I (e i)) =
      ((U (e i).1).weight (e i).2:ℝ)*I (e i) := by
    change (((U (e i).1).weight (e i).2/(m:ℚ):ℚ):ℝ)*_=_
    push_cast
    field_simp
  trans ∑ i : Fin (Fintype.card (Seeds U)), ((U (e i).1).weight (e i).2:ℝ)*I (e i)
  · exact Finset.sum_congr rfl fun i _ => (congrArg (((combine hm U).weight i:ℝ) * ·) (atSeed i)).trans (weight i)
  exact (e.sum_comp (fun s => ((U s.1).weight s.2:ℝ)*I s)).trans (by rw [Fintype.sum_sigma]; rfl)

/--
---
conclusion: Lax641446.ComparisonTemplates.bounded_sum
---
The padded measure is concentrated on the embedded original vectors.
Both score bounds therefore hold on every component of the combined comparison.
-/
theorem bounded_sum {b a m : ℕ} (hm : 0<m) (U : Fin m → Scheme b a) (R : ℕ) (bounds : ∀ i, (U i).bounded R) :
    (combine hm U).bounded R := by
  intro i
  let s := (Fintype.equivFin (Seeds U)).symm i
  change Fin (Fintype.card (Seeds U)) at i
  rw [combined_law hm U i]
  have eq (side) : (combine hm U).score side i = fun v => (U s.1).score side s.2 (restrict (fits U s.1) v) := funext (combined_score hm U side i)
  simp only [eq]
  apply Measure.ae_smul_measure
  let good (v : Fin (dimension U) → ℝ) := ∀ side w, |(U s.1).score side s.2 (restrict (fits U s.1) v) w|≤R
  have mr : Measurable (restrict (fits U s.1)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have measurable : MeasurableSet {v | good v} := by
    change MeasurableSet {v | ∀ side w, _}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun side => MeasurableSet.iInter fun w => measurableSet_le (continuous_abs.measurable.comp (((measurable_pi_apply w).comp (score_m _ side s.2)).comp mr)) measurable_const
  apply (ae_map_iff (embed_m (n:=(U s.1).dimension) (d:=dimension U)).aemeasurable measurable).2
  filter_upwards [bounds s.1 s.2] with v hv
  simpa only [good,restrict_embed] using hv

end
end Lax641446Proofs.ComparisonTemplates
