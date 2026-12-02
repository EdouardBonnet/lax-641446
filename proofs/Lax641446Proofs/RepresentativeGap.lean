import Lax641446.RepresentativeGap
import Lax641446.GapEstimates
import Lax641446Proofs.WeightNormalization
import Lax641446Proofs.WeightReplication

namespace Lax641446Proofs.RepresentativeGap

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters Lax641446.CompiledInstances
open Lax641446.FiniteWeights Lax641446.WeightNormalization Lax641446.WeightReplacement Lax641446.WeightReplication

/--
---
conclusion: Lax641446.RepresentativeGap.reduction
---
Normalize the retained law and compare its integer replication to the original. The score gap and the tether contribution then exclude every cheap nontrivial union of clusters.
-/
theorem reduction (q : ℕ) (hq : 0 < q) :
  ∃ (W : ℚ) (K : Formula → Core), Writers K ∧
    (∀ F, totalWeight (K F).graph ≤ W) ∧
    (∀ F, Satisfiable F → ∃ S, rounded (K F) S = S ∧ Balanced S ∧ (K F).graph.cutCapacity S ≤ 22) ∧
    (∀ F, ¬ Satisfiable F → ∀ S, rounded (K F) S = S → IsCut S →
      (q : ℚ) * demand S / ((K F).graph.n : ℚ)^2 < (K F).graph.cutCapacity S) := by
  obtain ⟨κ,W,K,hqκ,writer,weight,yes,no⟩ := compile q hq
  refine ⟨W,K,writer,weight,yes,?_⟩
  intro F hn S hfix hs
  obtain ⟨w⟩ := no F hn S hfix hs
  let r := normalized w.retainedLower
  let p := countingWeights w.multiplier r
  have hlo := w.retained_mass
  have hpos : 0 < total w.retainedLower := by linarith
  have hr : ∀ i, 0 ≤ r i := Lax641446Proofs.WeightNormalization.normalized_nonneg w.lower_nonneg hpos
  have hr₁ : total r = 1 := normalized_total hpos
  have hdom := normalized_le_twice w.mu_nonneg w.lower_le (by norm_num : (1:ℝ)/10^6 ≤ 1/2) hlo
  have hw : ∀ i, 0 ≤ p i := Lax641446Proofs.WeightReplication.counting_nonneg _ _
  have hp₁ : total p = 1 := counting_total w.multiplier w.multiplier_pos hr hr₁
  have hrep (i) (hi : 0 < r i) := (counting_bounds w.multiplier w.multiplier_pos hr hr₁
    (by simpa using w.enough_keys) w.enough_copies i hi).2
  have ht := variance_transfer hw w.mu_nonneg hr hp₁ w.mu_total hr₁ hdom hrep w.color
  have νpos := Lax641446Proofs.FiniteWeights.variance_nonneg w.mu_nonneg w.mu_total w.color
  have aux := Lax641446Proofs.WeightReplacement.auxiliary_nonneg hw r
  have hL := Lax641446Proofs.FiniteWeights.disagreement_nonneg aux hr w.color
  have hN : (0:ℝ) < (K F).graph.n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (K F).graph.two_le
  have hz₀ : (0:ℝ) < (S.card : ℝ) / (K F).graph.n := div_pos (by exact_mod_cast hs.1) hN
  have hz₁ : (S.card : ℝ) / (K F).graph.n < 1 := (div_lt_one hN).mpr (by exact_mod_cast hs.2)
  have hv := w.counting_mass
  change mass p w.color * (1 - mass p w.color) ≤ _ at ht
  rw [← hv] at ht
  have strong : (κ:ℝ) * (((S.card : ℝ) / (K F).graph.n) * (1 - (S.card : ℝ) / (K F).graph.n)) <
      ((K F).graph.cutCapacity S : ℝ) := by
    by_contra! small
    exact Lax641446.GapEstimates.soundness_contradiction (by exact_mod_cast hq.trans_le hqκ) hz₀ hz₁ νpos hL small w.tethers ht w.raw_le w.score_gap
  have weaken := (mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ κ by exact_mod_cast hqκ)
    (mul_nonneg hz₀.le (sub_nonneg.mpr hz₁.le))).trans_lt strong
  have eqn : (q:ℝ) * (S.card * ((K F).graph.n - (S.card : ℝ))) / ((K F).graph.n : ℝ)^2 =
      q * (((S.card : ℝ) / (K F).graph.n) * (1 - (S.card : ℝ) / (K F).graph.n)) := by field_simp
  dsimp [demand]
  rw [← eqn] at weaken
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast [Nat.cast_sub hs.2.le]
  exact weaken

end Lax641446Proofs.RepresentativeGap
