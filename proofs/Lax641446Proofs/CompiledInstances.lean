import Lax641446.CompiledInstances
import Lax641446.ThresholdCuts
import Lax641446Proofs.ThresholdCuts

namespace Lax641446Proofs.CompiledInstances

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters
open Lax641446.CompiledInstances Lax641446.ThresholdCuts

/--
---
conclusion: Lax641446.CompiledInstances.construct_scores
---
Build the numbered graph from the two experiments. Upper rounding and tethers add at most
$3/2$ to the comparison mass. The same graph supports the satisfying truth scores and
every coloring of the representatives in an unsatisfiable instance.
-/
theorem construct_scores (q : ℕ) (hq : 0 < q) :
  ∃ (κ : ℕ) (W : ℚ) (K : Formula → Core), q ≤ κ ∧ Writers K ∧
    (∀ F, totalWeight (K F).graph ≤ W) ∧
    (∀ F, Satisfiable F → Nonempty (Lax641446.ThresholdCuts.Profile (K F))) ∧
    (∀ F, ¬ Satisfiable F → Nonempty (Lax641446.KeyGraphs.SoundModel (K F) κ)) := by
  obtain ⟨κ,W,T,large,write,budget,yes,no⟩ := score_experiments q hq
  have hk := hq.trans_le large
  refine ⟨κ,W+3/2,fun F => (T F).core κ,large,write,?_,?_,?_⟩
  · intro F
    change totalWeight ((T F).core κ).graph ≤ W+3/2
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact ((T F).weight_bound κ hk).trans (add_le_add (budget F) (le_refl (3/2 : ℝ)))
  · exact fun F h => (T F).profile κ hk (yes F h)
  · exact fun F h => (T F).sound_model κ (no F h)

/--
---
conclusion: Lax641446.CompiledInstances.compile
---
Apply the common-threshold lemma to a satisfying assignment. For an unsatisfiable formula, color the fixed key system by the cut and use its representative and tether edges.
-/
theorem compile (q : ℕ) (hq : 0 < q) :
    ∃ (κ : ℕ) (W : ℚ) (K : Formula → Core), q ≤ κ ∧ Writers K ∧
      (∀ F, totalWeight (K F).graph ≤ W) ∧
      (∀ F, Satisfiable F → ∃ S, rounded (K F) S = S ∧ Balanced S ∧ (K F).graph.cutCapacity S ≤ 22) ∧
      (∀ F, ¬ Satisfiable F → ∀ S, rounded (K F) S = S → IsCut S →
        Nonempty (ScoreCut κ ((S.card : ℝ) / (K F).graph.n) ((K F).graph.cutCapacity S))) := by
  obtain ⟨κ,W,K,margin,writers,budget,yes,no⟩ := Lax641446.CompiledInstances.construct_scores q hq
  refine ⟨κ,W,K,margin,writers,budget,?_,?_⟩
  · intro F sat
    obtain ⟨profile⟩ := yes F sat
    exact balanced_cut (K F) profile
  · intro F unsat S fixed _
    obtain ⟨p⟩ := no F unsat
    obtain ⟨h,count,tether,raw⟩ := Lax641446.KeyGraphs.sound_cut p (Nat.cast_nonneg κ) S fixed
    exact ⟨{
      keys := p.population.keys
      original := p.population.original
      retainedLower := p.population.lower
      multiplier := p.population.multiplier
      color := h
      raw := Lax641446.KeyGraphs.keyCut p.raw h
      mu_nonneg := fun i => (Lax641446Proofs.ThresholdCuts.lower_nonneg p.population i).trans
        (Lax641446Proofs.ThresholdCuts.lower_le p.population i)
      mu_total := p.population.normalized_mass
      lower_nonneg := Lax641446Proofs.ThresholdCuts.lower_nonneg p.population
      lower_le := Lax641446Proofs.ThresholdCuts.lower_le p.population
      retained_mass := Lax641446Proofs.ThresholdCuts.retained_mass p.population
      multiplier_pos := p.population.multiplier_pos
      enough_keys := p.population.enough_keys
      enough_copies := Lax641446Proofs.ThresholdCuts.enough_copies p.population
      counting_mass := count
      tethers := tether
      raw_le := raw
      score_gap := p.score_gap h }⟩

end Lax641446Proofs.CompiledInstances
