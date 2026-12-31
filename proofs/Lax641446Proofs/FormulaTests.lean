import Lax641446.FormulaTests
import Lax641446Proofs.NumberedTests
import Mathlib.Tactic

namespace Lax641446Proofs.FormulaTests
open Lax641446.FormulaTests Lax641446.PencilPresentation Lax641446.PrimitiveFamily Lax641446.MaskedParity
open Lax641446.QuadraticLines Lax641446.FormulaAddresses Lax641446.GapReduction Lax641446.MatrixQuestions
open Lax641446.MatrixVerifier Lax641446.MatrixStability Lax641446.MatrixSoundness Lax641446.BlockLayout
open scoped BigOperators Classical
noncomputable section

/--
---
conclusion: Lax641446.FormulaTests.with_seeds
---
Use the binary addresses of the actual literal occurrences and all kinds
of ordinary tests with their compiled query lists. The satisfying matrix
oracle passes these lists and all supported lines. For an unsatisfiable
formula, take the common corrected directions and use the estimate on
each concrete rejection rate to force a satisfying assignment, yielding
the required contradiction.
-/
theorem with_seeds {K : Type} [Field K] [Fintype K] [CharP K 2] (F : Formula) (μ : ℝ) (mixing : μ≤1/10^6)
    (large : 128≤Fintype.card Kˣ) (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (C : Pencil K (width F) μ) :
    ∃ D : BitSystem (bits C), Lax641446.FiniteSeedLaws.Input D ∧ D.mixing=μ ∧ D.B=(Fintype.card Kˣ:ℝ) ∧ D.extras=Fintype.card (Kind K) ∧
      (∀ j, (D.ordinary j).arity=22) ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D tolerance) := by
  let label := (position C times).label
  obtain ⟨marg,raw,sat,unsat⟩ := Lax641446.NumberedTests.correct F C times label mixing large bit nb
  exact ⟨Lax641446.NumberedTests.system F C times label mixing bit nb marg,
    raw,rfl,rfl,rfl,fun _ => rfl,sat,unsat⟩

/--
---
conclusion: Lax641446.FormulaTests.construct
---
Use the formula-specific field and bit system constructed from the pencil
and retain its completeness and soundness properties.
-/
theorem construct {K : Type} [Field K] [Fintype K] [CharP K 2] (F : Formula) (μ : ℝ) (mixing : μ≤1/10^6)
    (large : 128≤Fintype.card Kˣ) (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (C : Pencil K (width F) μ) :
    ∃ D : BitSystem (bits C), D.mixing=μ ∧ D.B=(Fintype.card Kˣ:ℝ) ∧ D.extras=Fintype.card (Kind K) ∧
      (∀ j, (D.ordinary j).arity=22) ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D tolerance) := by
  obtain ⟨D,_,ok⟩ := Lax641446.FormulaTests.with_seeds F μ mixing large times bit nb C
  exact ⟨D,ok⟩

end
end Lax641446Proofs.FormulaTests
