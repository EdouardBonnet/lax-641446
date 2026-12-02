/-
Copyright (c) 2026 OpenAI. All rights reserved.
Adapted from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 for the Lax archive.
-/
import Lax641446.FiniteCuts

namespace Lax641446Proofs.FiniteCuts

open Lax641446.FiniteCuts

theorem cut_card_le (G : Graph) (S : Finset (Fin G.n)) : S.card ≤ G.n := by
  simpa using Finset.card_le_card (Finset.subset_univ S)

theorem cut_denominator_pos (G : Graph) {S : Finset (Fin G.n)} (hS : IsCut S) :
    (0 : ℚ) < (S.card : ℚ) * (G.n - S.card : ℕ) := by
  exact mul_pos (Nat.cast_pos.mpr hS.1) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS.2))

theorem Graph.cutCapacity_nonneg (G : Graph) (S : Finset (Fin G.n)) :
    0 ≤ G.cutCapacity S := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => G.nonnegative i j))

theorem Graph.cutRatio_nonneg (G : Graph) (S : Finset (Fin G.n)) :
    0 ≤ G.cutRatio S := by
  exact div_nonneg (Graph.cutCapacity_nonneg G S) (by positivity)

theorem Graph.phi_le_cutRatio (G : Graph) {S : Finset (Fin G.n)} (hS : IsCut S) :
    G.phi ≤ G.cutRatio S := by
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨S, mem_cuts.mpr hS, rfl⟩)

/--
---
conclusion: Lax641446.FiniteCuts.attained
---
-/
theorem Graph.exists_minimizing_cut (G : Graph) :
    ∃ S : Finset (Fin G.n), IsCut S ∧ G.cutRatio S = G.phi := by
  obtain ⟨S, hS, hv⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((cuts G.n).image G.cutRatio) ((cuts_nonempty G).image _))
  exact ⟨S, mem_cuts.mp hS, hv⟩

theorem Graph.phi_nonneg (G : Graph) : 0 ≤ G.phi := by
  obtain ⟨S, _, hS⟩ := Graph.exists_minimizing_cut G
  rw [← hS]
  exact Graph.cutRatio_nonneg G S

/-- In particular, strict soundness for every cut implies strict soundness for the minimum. -/
theorem Graph.lt_phi_iff (G : Graph) (r : ℚ) :
    r < G.phi ↔ ∀ S : Finset (Fin G.n), IsCut S → r < G.cutRatio S := by
  constructor
  · intro hr S hS
    exact hr.trans_le (Graph.phi_le_cutRatio G hS)
  · intro h
    obtain ⟨S, hS, heq⟩ := Graph.exists_minimizing_cut G
    simpa [heq] using h S hS

/--
---
conclusion: Lax641446.FiniteCuts.unit_demands
---
-/
theorem Graph.separated_demand (G : Graph) (S : Finset (Fin G.n)) :
    (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, G.demand i j) = S.card * (G.n - S.card) := by
  have hne (i : Fin G.n) (hi : i ∈ S) (j : Fin G.n) (hj : j ∈ Finset.univ \ S) :
      i ≠ j := by
    intro hij
    exact (Finset.mem_sdiff.mp hj).2 (hij ▸ hi)
  have hc : (Finset.univ \ S).card = G.n - S.card := by
    simp [Finset.card_sdiff]
  calc
    _ = ∑ _i ∈ S, ∑ _j ∈ Finset.univ \ S, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact G.demand_of_ne (hne i hi j hj)
    _ = _ := by simp [hc]

end Lax641446Proofs.FiniteCuts
