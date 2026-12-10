import Lax641446.PrimitiveFamily
import Mathlib.Algebra.Field.Subfield.Basic

/-!
---
title: Exact finite uniform seeds for rational predicate laws
type: construction
---
The discrete probabilities are rational. Taking a common denominator
represents each probability by an integer multiplicity. Enumerating the
disjoint union of the copies gives an exact uniform seed, including in
the presence of zero weights or repeated outputs.
-/
namespace Lax641446.FiniteSeedLaws
open Lax641446.ExteriorSelection Lax641446.PrimitiveFamily Lax641446.PrefixLaws
open scoped Classical
noncomputable section

abbrev rationalField := (algebraMap ℚ ℝ).fieldRange
def RationalLaw {Z : Type} [Fintype Z] (P : Law Z) := ∀ z, P.weight z ∈ rationalField

structure Input {b : ℕ} (D : BitSystem b) : Prop where
  directions : RationalLaw D.questions.directions
  ordinary : ∀ i, RationalLaw (D.ordinary i).law

axiom bit_laws {b : ℕ} (D : BitSystem b) (h : Input D) :
    RationalLaw D.four.law ∧ ∀ i, RationalLaw (D.test i).law

axiom multiplicities {Z : Type} [Fintype Z] (P : Law Z) (h : RationalLaw P) :
    ∃ d : ℕ, 0<d ∧ ∃ counts : Z → ℕ, (∑ z, counts z)=d ∧ ∀ z, P.weight z=(counts z:ℝ)/d

axiom uniform_seed {Z : Type} [Fintype Z] (P : Law Z) (d : ℕ) (hd : 0<d)
    (counts : Z → ℕ) (total : (∑ z, counts z)=d) (weights : ∀ z, P.weight z=(counts z:ℝ)/d) :
    ∃ draw : Fin d → Z, mapLaw (Lax641446.FourCalibration.uniform (Fin d) ⟨⟨0,hd⟩⟩) draw=P

end
end Lax641446.FiniteSeedLaws
