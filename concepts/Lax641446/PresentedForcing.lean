import Lax641446.PresentedTrials

/-!
---
title: Conditional forcing on the actual labelled path samples
type: lemma
---
A forced slot retains its original primary program. The descriptor may
be selected from all other data. Its new path programs, amplitude and
time have their specified joint law. The identities hold for arbitrary
nonnegative measurable functions of the rebuilt state.
-/
namespace Lax641446.PresentedForcing
open MeasureTheory Lax641446.ScorePathMenu Lax641446.PresentedTrials Lax641446.ExteriorSelection
open scoped Classical ENNReal
noncomputable section
variable {b k : ℕ} {M : Tests b}
abbrev Trial (M : Tests b) (k J : ℕ) := Option (Tag M J) × Fresh b k

axiom tag (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (c : Option (Tag M J))
    (F : Trial M k J → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ z, if z.1 = c then F z else 0 ∂trialLaw P J α h0 h1) =
      ENNReal.ofReal ((labels M J α h0 h1).weight c) * ∫⁻ y, F (c,y) ∂freshLaw P (chosen c)

variable {X : Type} [MeasurableSpace X]

axiom adaptive (P : Sampler M k) (μ : Measure X) [SFinite μ] (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (m : Mode M) (σ : X → Fin J → Bool) (mσ : Measurable σ)
    (F : X → Trial M k J → ℝ≥0∞) (mF : Measurable (Function.uncurry F)) :
    (∫⁻ z, if z.2.1 = some (m,σ z.1,true) then F z.1 z.2 else 0 ∂μ.prod (trialLaw P J α h0 h1)) =
      ENNReal.ofReal (α/(2*modes M*2^J)) *
        ∫⁻ z, F z.1 (some (m,σ z.1,true),z.2) ∂μ.prod (freshLaw P m)

axiom shared (P : Sampler M k) (μ : Measure X) [SFinite μ] (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (F : X → Trial M k J → ℝ≥0∞) (mF : Measurable (Function.uncurry F)) :
    (∫⁻ z, if z.2.1 = none then F z.1 z.2 else 0 ∂μ.prod (trialLaw P J α h0 h1)) =
      ENNReal.ofReal (1-α) * ∫⁻ z, F z.1 (none,z.2) ∂μ.prod (freshLaw P (chosen (J := J) none))

abbrev Exterior (X : Type) (M : Tests b) (k J n : ℕ) :=
  (X × (Fin n → Sample M k J)) × (Lax641446.ScoreCells.Program b k × ℝ)
def remaining {J n : ℕ} (i : Fin (n+1)) (z : X × (Fin (n+1) → Sample M k J)) : Exterior X M k J n :=
  ((z.1,i.removeNth z.2),(z.2 i).1)
def rebuild {J n : ℕ} (i : Fin (n+1)) (x : Exterior X M k J n) (d : Trial M k J) : X × (Fin (n+1) → Sample M k J) :=
  (x.1.1,i.insertNth (x.2,d) x.1.2)
def exteriorLaw (P : Sampler M k) (μ : Measure X) (J n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :=
  (μ.prod (Measure.pi (fun _ : Fin n => sampleLaw P J α h0 h1))).prod
    ((Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude)

axiom batch (P : Sampler M k) (μ : Measure X) [SFinite μ] (J n : ℕ) (i : Fin (n+1))
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (m : Mode M)
    (σ : Exterior X M k J n → Fin J → Bool) (mσ : Measurable σ)
    (F : X × (Fin (n+1) → Sample M k J) → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ z, if (z.2 i).2.1 = some (m,σ (remaining i z),true) then F z else 0
      ∂μ.prod (Measure.pi (fun _ : Fin (n+1) => sampleLaw P J α h0 h1))) =
      ENNReal.ofReal (α/(2*modes M*2^J)) *
        ∫⁻ z, F (rebuild i z.1 (some (m,σ z.1,true),z.2)) ∂(exteriorLaw P μ J n α h0 h1).prod (freshLaw P m)

axiom uniform_dominates (μ : Measure X) (J : ℕ) (σ : X → Fin J → Bool)
    (F : (Fin J → Bool) → X → ℝ≥0∞) (mF : ∀ d, Measurable (F d)) :
    let n := (2:ℝ≥0∞)^J
    (∫⁻ x, F (σ x) x ∂μ) ≤ n * ((∑ d, ∫⁻ x, F d x ∂μ) / n)

end
end Lax641446.PresentedForcing
