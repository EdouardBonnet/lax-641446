import Lax641446.NumericalExperiments

namespace Lax641446Proofs.NumericalExperiments

open MeasureTheory Lax641446.NumericalExperiments Lax641446.RationalTables

noncomputable section
open scoped Classical

private theorem collect {k : ℕ} (E : Experiment k) (u : Fin k → ℝ) :
    ∑ i, E.law i*u i = ∑ s, (E.seed s : ℝ)*∑ j, E.entry (E.pattern s) j*u (E.key s j) := by
  unfold Experiment.law push
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => by simp [ite_mul])

/--
---
conclusion: Lax641446.NumericalExperiments.Template.integrate
---
Push each finite numerical measure through its measurable local outcome map.
On the finite outcome space integration is a sum over singletons. Then group
the terms with the same global key across all rationally weighted seeds.
-/
theorem integrate {k : ℕ} (X : Template k) (u : Fin k → ℝ) :
    X.average (fun s x => u (X.result s x)) = ∑ i, X.experiment.law i*u i := by
  rw [collect]
  unfold Template.average
  refine Finset.sum_congr rfl fun s _ => congrArg ((X.seed s : ℝ) * ·) ?_
  let p := X.pattern s
  let m := X.law p
  let f := X.outcome p
  let g (j : Fin X.slots) := u (X.key s j)
  let _ : IsFiniteMeasure m := X.finite p
  have measurable : Measurable f := X.measurable p
  have integrable : Integrable g (m.map f) := Integrable.of_finite
  change (∫ x, g (f x) ∂m) = ∑ j, m.real (f ⁻¹' {j})*g j
  rw [← integral_map measurable.aemeasurable integrable.aestronglyMeasurable,integral_fintype integrable]
  simp only [map_measureReal_apply measurable (measurableSet_singleton _),smul_eq_mul]

end
end Lax641446Proofs.NumericalExperiments
