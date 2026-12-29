import Lax641446.UniformMixtures
import Lax641446Proofs.PresentedTrials

namespace Lax641446Proofs.UniformMixtures
open MeasureTheory Lax641446.UniformMixtures
open scoped ENNReal Classical
noncomputable section
variable {I J X Y : Type} [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]

theorem apply (μ : I → Measure X) (s : Set X) :
    mix μ s = (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ i, μ i s := by
  rw [mix,Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]

theorem finite (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] :
    IsFiniteMeasure (mix μ) := by
  constructor
  rw [apply]
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity))
      (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _)

theorem map (μ : I → Measure X) {f : X → Y} (hf : Measurable f) :
    (mix μ).map f = mix (fun i => (μ i).map f) := by
  ext s hs
  simp only [Measure.map_apply hf hs,apply]

theorem const [Nonempty I] (μ : Measure X) : mix (fun _ : I => μ) = μ := by
  ext s _
  rw [apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp),one_mul]

theorem reindex (e : I ≃ J) (μ : J → Measure X) :
    mix (fun i => μ (e i))=mix μ := by
  ext s _
  rw [apply,apply,Fintype.card_congr e,e.sum_comp (fun j => μ j s)]

/--
---
conclusion: Lax641446.UniformMixtures.prod
---
On a rectangle expand the two seed averages. The product of
their sums is the sum over ordered pairs, with normalization
given by the product cardinality.
-/
theorem prod {I J X Y : Type} [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : I → Measure X) (ν : J → Measure Y)
    [∀ i, IsFiniteMeasure (μ i)] [∀ j, IsFiniteMeasure (ν j)] :
    (mix μ).prod (mix ν) = mix (fun p : I × J => (μ p.1).prod (ν p.2)) := by
  have := finite μ
  have := finite ν
  apply Measure.prod_eq
  intro s t _ _
  simp only [apply,Measure.prod_prod,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (by simp) (by simp),mul_mul_mul_comm]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

/--
---
conclusion: Lax641446.UniformMixtures.pi
---
For a measurable box expand the product of the one-coordinate
averages. A term chooses one seed in each coordinate and gives
the conditional product measure of this box. The product of the
reciprocal cardinalities is the reciprocal product cardinality.
-/
theorem pi {I : Type} [Fintype I] [DecidableEq I] {J X : I → Type} [∀ i, Fintype (J i)]
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, J i → Measure (X i))
    [∀ i j, IsFiniteMeasure (μ i j)] :
    Measure.pi (fun i => mix (μ i)) =
      mix (fun z : ∀ i, J i => Measure.pi (fun i => μ i (z i))) := by
  have : ∀ i, IsFiniteMeasure (mix (μ i)) := fun i => finite _
  apply Measure.pi_eq
  intro s ms
  simp only [apply,Measure.pi_pi,Fintype.card_pi,Nat.cast_prod,Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun i j => μ i j (s i)),ENNReal.prod_inv_distrib (by
    intro i _ j _ _
    exact Or.inr (by simp))]

end
end Lax641446Proofs.UniformMixtures
