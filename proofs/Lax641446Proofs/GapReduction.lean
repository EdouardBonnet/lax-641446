/-
Copyright (c) 2026 OpenAI. All rights reserved.
Adapted from openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 for the Lax archive.
-/
import Lax641446.GapReduction
import Lax641446Proofs.FiniteCuts
import Mathlib.Tactic

namespace Lax641446Proofs.GapReduction

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446Proofs.FiniteCuts

@[simp] theorem bitsOfCut_length (G : Graph) (S : Finset (Fin G.n)) :
    (bitsOfCut G S).length = G.n := by simp [bitsOfCut]

@[simp] theorem cutOfBits_bitsOfCut (G : Graph) (S : Finset (Fin G.n)) :
    cutOfBits G (bitsOfCut G S) = S := by
  ext i
  simp [cutOfBits, bitsOfCut]

/--
---
conclusion: Lax641446.GapReduction.exists_approximation_answer
---
-/
theorem exists_approximation_answer (G : Graph) {C : ℝ} (hC : 1 ≤ C) :
    ∃ s, ApproxAnswer C G s := by
  obtain ⟨S, hS, hmin⟩ := Lax641446.FiniteCuts.attained G
  refine ⟨bitsOfCut G S, bitsOfCut_length G S, ?_, ?_⟩
  · simpa using hS
  · rw [cutOfBits_bitsOfCut, hmin]
    have hp : (0 : ℝ) ≤ G.phi := by exact_mod_cast Graph.phi_nonneg G
    simpa using mul_le_mul_of_nonneg_right hC hp

/--
---
conclusion: Lax641446.GapReduction.gap_decision_correct
---
-/
theorem gap_decision_correct {F : Formula} {I : Instance} {C : ℝ} {B : ℚ}
    (hC : 0 ≤ C) (hCB : C ≤ (B : ℝ))
    (hyes : Satisfiable F → I.graph.phi ≤ I.threshold)
    (hno : ¬ Satisfiable F → (B : ℝ) * I.threshold < I.graph.phi)
    {s : BitString} (hs : ApproxAnswer C I.graph s) :
    decideGap B I s = true ↔ Satisfiable F := by
  simp only [decideGap, decide_eq_true_eq]
  constructor
  · intro hratio
    by_contra hunsat
    have hno' := hno hunsat
    have hp : (I.graph.phi : ℝ) ≤ I.graph.cutRatio (cutOfBits I.graph s) := by
      exact_mod_cast Graph.phi_le_cutRatio I.graph hs.2.1
    have hr : (I.graph.cutRatio (cutOfBits I.graph s) : ℝ) ≤ (B : ℝ) * I.threshold := by
      exact_mod_cast hratio
    linarith only [hno', hp, hr]
  · intro hsat
    have hp : (I.graph.phi : ℝ) ≤ I.threshold := by exact_mod_cast hyes hsat
    have ha : (0 : ℝ) ≤ I.threshold := by exact_mod_cast I.threshold_pos.le
    have hbound := hs.2.2.trans (mul_le_mul_of_nonneg_left hp hC)
    have hbound' := hbound.trans (mul_le_mul_of_nonneg_right hCB ha)
    exact_mod_cast hbound'

end Lax641446Proofs.GapReduction
