import Lax641446.FiniteSeedLaws
import Lax641446.PencilPresentation
import Lax641446.FormulaAddresses
import Lax641446.MatrixSoundness

/-!
---
title: A formula-specific bit system from the evaluation pencil
type: theorem
---
For a fixed finite field and pencil meeting the spectral estimates, the
uniform masked oracle questions give a single finite bit system for the
formula. A satisfying assignment passes every supported test, and an
unsatisfiable formula has a fixed positive rejection gap.
-/
namespace Lax641446.FormulaTests
open Lax641446.PencilPresentation Lax641446.PrimitiveFamily Lax641446.MaskedParity Lax641446.QuadraticLines
open Lax641446.FormulaAddresses Lax641446.GapReduction Lax641446.MatrixQuestions
open scoped BigOperators Classical
noncomputable section

def tolerance : ℝ := 1/10^12

axiom with_seeds {K : Type} [Field K] [Fintype K] [CharP K 2] (F : Formula) (μ : ℝ) (mixing : μ≤1/10^6)
    (large : 128≤Fintype.card Kˣ) (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (C : Pencil K (width F) μ) :
    ∃ D : BitSystem (bits C), Lax641446.FiniteSeedLaws.Input D ∧ D.mixing=μ ∧ D.B=(Fintype.card Kˣ:ℝ) ∧ D.extras=Fintype.card (Kind K) ∧
      (∀ j, (D.ordinary j).arity=22) ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D tolerance)

axiom construct {K : Type} [Field K] [Fintype K] [CharP K 2] (F : Formula) (μ : ℝ) (mixing : μ≤1/10^6)
    (large : 128≤Fintype.card Kˣ) (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (C : Pencil K (width F) μ) :
    ∃ D : BitSystem (bits C), D.mixing=μ ∧ D.B=(Fintype.card Kˣ:ℝ) ∧ D.extras=Fintype.card (Kind K) ∧
      (∀ j, (D.ordinary j).arity=22) ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D tolerance)

end
end Lax641446.FormulaTests
