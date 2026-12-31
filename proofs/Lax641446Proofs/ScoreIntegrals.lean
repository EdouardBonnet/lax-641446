import Lax641446.ScoreIntegrals
import Lax641446Proofs.UniformMixtures

namespace Lax641446Proofs.ScoreIntegrals
open MeasureTheory Lax641446.RoundedScores Lax641446.FiniteLaws
open Lax641446.UniformMixtures Lax641446.CommonDraws Lax641446.ScoreKeys
open scoped ENNReal Classical
noncomputable section
open Lax641446.ScoreIntegrals
set_option backward.isDefEq.respectTransparency false

variable {b : ℕ} {X : Type} [MeasurableSpace X]

theorem integrable (μ : Measure X) [IsFiniteMeasure μ] {g : Score b → Score b → ℝ} (h : Test g)
    {f u : X → Score b} (mf : Measurable f) (mu : Measurable u) :
    Integrable (fun x => g (f x) (u x)) μ := by
  obtain ⟨B,bd⟩ := h.2
  exact Integrable.of_bound (h.1.comp (mf.prodMk mu)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using bd (f x) (u x))

theorem observed (μ : Measure X) [IsFiniteMeasure μ] (f : Bool → X → Score b)
    (mf : ∀ s, Measurable (f s)) : Realized (value μ f) := by
  refine ⟨μ.map (fun x => (f false x,f true x)),inferInstance,fun g h => ?_⟩
  exact (integral_map ((mf false).prodMk (mf true)).aemeasurable h.1.aestronglyMeasurable).symm

/--
---
conclusion: Lax641446.ScoreIntegrals.condition
---
Push each conditional measure to its score pair. Integrate a
bounded test against the finite sum and take out its common factor.
-/
theorem condition {I : Type} [Fintype I] (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (f : Bool → X → Score b) (mf : ∀ s, Measurable (f s)) :
    Splits (value (mix μ) f) (fun i => value (μ i) f) := by
  refine ⟨fun i => observed _ f mf,fun g h => ?_⟩
  unfold value mix
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable (μ i) h (mf false) (mf true))]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,one_div,Finset.mul_sum]

/--
---
conclusion: Lax641446.ScoreIntegrals.scale
---
Multiply each finite score measure by the nonnegative weight.
The same scalar factors out of the average.
-/
theorem scale {I : Type} [Fintype I] {K : Cost b} {D : I → Cost b} (h : Splits K D)
    (a : ℝ) (ha : 0≤a) : Splits (fun g => a*K g) (fun i g => a*D i g) := by
  refine ⟨fun i => ?_,fun g hg => ?_⟩
  · obtain ⟨μ,hμ,e⟩ := h.finite i
    have : IsFiniteMeasure (ENNReal.ofReal a • μ) :=
      ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    refine ⟨_,this,fun g hg => ?_⟩
    rw [integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul,←e g hg]
  · rw [h.eq g hg,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/--
---
conclusion: Lax641446.ScoreIntegrals.sum
---
For each seed add the finitely many score measures. Boundedness
permits integrating term by term. Exchange the two finite sums.
-/
theorem sum {I J : Type} [Fintype I] [Fintype J] (K : J → Cost b) (D : J → I → Cost b)
    (h : ∀ j, Splits (K j) (D j)) :
    Splits (fun g => ∑ j, K j g) (fun i g => ∑ j, D j i g) := by
  refine ⟨fun i => ?_,fun g hg => ?_⟩
  · have part : ∀ j, Realized (D j i) := fun j => (h j).finite i
    unfold Realized at part
    choose μ hm e using part
    refine ⟨∑ j, μ j,inferInstance,fun g hg => ?_⟩
    rw [integral_finsetSum_measure (fun j _ => integrable (μ j) hg measurable_fst measurable_snd)]
    exact Finset.sum_congr rfl fun j _ => e j g hg
  · simp_rw [fun j => (h j).eq g hg,Finset.mul_sum]
    exact Finset.sum_comm

theorem add {I : Type} [Fintype I] {K K' : Cost b} {D D' : I → Cost b}
    (h : Splits K D) (h' : Splits K' D') :
    Splits (fun g => K g+K' g) (fun i g => D i g+D' i g) := by
  have x := Lax641446.ScoreIntegrals.sum (fun i : Bool => if i then K else K') (fun i => if i then D else D')
    (by intro j; cases j <;> simp [h,h'])
  simpa only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] using x

/--
---
conclusion: Lax641446.ScoreIntegrals.restrict
---
The two events have identical preimages in the common space.
Restrict its measure there and keep the same projections.
-/
theorem restrict {Y : Type} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {R : X → Y → Prop} (h : Coupled μ ν R) (A : Set X) (B : Set Y)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (eq : ∀ x y, R x y → (x∈A ↔ y∈B)) :
    Coupled (μ.restrict A) (ν.restrict B) R := by
  obtain ⟨Ω,_,ρ,_,f,g,hf,hg,hr⟩ := h
  have same : f ⁻¹' A=g ⁻¹' B := Set.ext fun z => eq _ _ (hr z)
  exact ⟨Ω,_,ρ.restrict (f ⁻¹' A),inferInstance,f,g,hf.restrict_preimage ma,
    by rw [same]; exact hg.restrict_preimage mb,hr⟩

theorem onSet {I : Type} [Fintype I] (μ : I → Measure X) (A : Set X) (_ma : MeasurableSet A) :
    (mix μ).restrict A=mix (fun i => (μ i).restrict A) := by
  ext s hs
  simp only [UniformMixtures.apply,Measure.restrict_apply hs]

end
end Lax641446Proofs.ScoreIntegrals
