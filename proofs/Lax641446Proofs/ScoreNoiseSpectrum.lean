import Lax641446.ScoreNoiseSpectrum
import Lax641446Proofs.ScoreMarginals
import Lax641446Proofs.PrefixLaws

namespace Lax641446Proofs.ScoreNoiseSpectrum
open MeasureTheory Lax641446.ScoreMarginals Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.EntropyRounding
open Lax641446.ScoreNoiseSpectrum Lax641446Proofs.PrefixLaws
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
variable (μ : (i : ι) → Measure (X i)) {n : ℕ} [∀ i, IsProbabilityMeasure (μ i)]

private theorem stays (slot : ι → Fin n) (s : Finset ι) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    mean (maskLaw n ρ h0 h1) (fun m => if s ⊆ retained slot m then 1 else 0) = (1-ρ)^(s.image slot).card := by
  let A := s.image slot
  let q (i : Fin n) (b : Bool) : ℝ := if i ∈ A then (if b then 1 else 0) else 1
  have ev (m : Fin n → Bool) : s ⊆ retained slot m ↔ ∀ i ∈ A, m i = true := by
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp (h hj)).2
    · intro h j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ (Finset.mem_image_of_mem slot hj)⟩
  have point (m) : (if s ⊆ retained slot m then (1:ℝ) else 0) = ∏ i, q i (m i) := by
    by_cases ok : s ⊆ retained slot m
    · rw [if_pos ok]
      symm
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ A <;> simp [q,hi,fun j hj => (ev m).mp ok j hj]
    · rw [if_neg ok]
      obtain ⟨i,hh⟩ := not_forall.mp (mt (ev m).mpr ok)
      obtain ⟨hi,miss⟩ := Classical.not_imp.mp hh
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q,hi,miss])).symm
  have per (i : Fin n) : (∑ b, (coin ρ h0 h1).weight b*q i b) = if i ∈ A then 1-ρ else 1 := by
    by_cases h : i ∈ A <;> simp [q,h,coin]
  simp only [mean,maskLaw,sampled,point,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => (coin ρ h0 h1).weight b*q i b)]
  simp only [per]
  change (∏ i, if i ∈ A then 1-ρ else 1) = (1-ρ)^A.card
  rw [Fintype.prod_ite_mem A (fun _ => 1-ρ)]
  simp

private theorem integrated {α : Type} [Fintype α] (P : Law α) (R : α → Finset ι) (e : Finset ι → ℝ) :
    mean P (fun m => ∑ t ∈ (R m).powerset, e t) =
      ∑ t : Finset ι, mean P (fun m => if t ⊆ R m then 1 else 0)*e t := by
  have eq (m) : (R m).powerset = Finset.univ.filter (fun t : Finset ι => t ⊆ R m) := by ext; simp
  simp_rw [eq,Finset.sum_filter]
  unfold mean
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro m _
  by_cases hit : t ⊆ R m <;> simp [hit]

/--
---
conclusion: Lax641446.ScoreNoiseSpectrum.spectrum
---
Given the retained slots, the cross moment equals the sum of the
energies on supported active sets. An active set survives with one
factor of the retention probability for each distinct slot it meets.
-/
theorem spectrum (slot : ι → Fin n) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (f : ((i : ι) → X i) → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    noise μ slot ρ h0 h1 f = 2*∑ s : Finset ι, (1-(1-ρ)^(s.image slot).card)*mass μ f s := by
  let e := mass μ f
  have all : (∫ x, (f x)^2 ∂Measure.pi μ) = ∑ s : Finset ι, e s := by
    have sp (x y : (i : ι) → X i) : splice Finset.univ x y = x := by funext i; simp [splice]
    have full (x : (i : ι) → X i) : reveal μ Finset.univ f x = f x := by simp [reveal,sp]
    simpa only [full, Finset.powerset_univ,e,mass] using
      Lax641446.ScoreMarginals.energy μ Finset.univ f mf C cap
  have d m : (∫ x, ∫ y, (f x-f (splice (retained slot m) x y))^2 ∂Measure.pi μ ∂Measure.pi μ) =
      2*((∑ t, e t)-∑ t ∈ (retained slot m).powerset, e t) := by
    rw [Lax641446.ScoreMarginals.distance μ _ f mf C cap,all,Lax641446.ScoreMarginals.energy μ _ f mf C cap]
    rfl
  simp only [noise,d,mean_scale,mean_sub,mean_const,integrated,stays,←Finset.sum_sub_distrib]
  apply congrArg (fun x : ℝ => 2*x)
  apply Finset.sum_congr rfl
  intro t _
  dsimp [e]
  ring

private theorem coefficient (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k d : ℕ)
    (big : 1 ≤ k*ρ) (kd : k ≤ d) : 1 ≤ 2*(1-(1-ρ)^d) := by
  have pos : 0 ≤ 1-ρ := by linarith
  have hp : 0 < 1+ρ := by linarith
  have small : 1-ρ ≤ 1/(1+ρ) := (le_div_iff₀ hp).mpr (by nlinarith [sq_nonneg ρ])
  have a := pow_le_pow_left₀ pos small d
  rw [div_pow,one_pow] at a
  have b := (le_div_iff₀ (pow_pos hp d)).mp a
  have dn : (k:ℝ) ≤ d := by exact_mod_cast kd
  have lb := one_add_mul_le_pow (by linarith : -2 ≤ ρ) d
  have two : 2 ≤ (1+ρ)^d := by linarith only [big,mul_le_mul_of_nonneg_right dn h0,lb]
  nlinarith only [b,mul_le_mul_of_nonneg_left two (pow_nonneg pos d)]

/--
---
conclusion: Lax641446.ScoreNoiseSpectrum.tail
---
Above the degree cutoff the noise coefficient is at least 1, by
Bernoulli's inequality. All other energies and coefficients are
nonnegative, so discarding them bounds the high-degree mass.
-/
theorem tail (slot : ι → Fin n) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (k : ℕ) (large : 1 ≤ k*ρ) (f : ((i : ι) → X i) → ℝ) (mf : Measurable f)
    (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∑ s : Finset ι with k < (s.image slot).card, mass μ f s) ≤ noise μ slot ρ h0 h1 f := by
  rw [Lax641446.ScoreNoiseSpectrum.spectrum μ slot ρ h0 h1 f mf C cap,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro s _
  have nonneg : 0 ≤ mass μ f s := integral_nonneg fun _ => sq_nonneg _
  by_cases hi : k < (s.image slot).card
  · rw [if_pos hi,←mul_assoc]
    exact le_mul_of_one_le_left nonneg (coefficient ρ h0 h1 k _ large hi.le)
  · rw [if_neg hi]
    have c : (1-ρ)^(s.image slot).card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr c) nonneg)

end
end Lax641446Proofs.ScoreNoiseSpectrum
