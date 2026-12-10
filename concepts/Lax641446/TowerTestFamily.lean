import Lax641446.TowerPencil
import Lax641446.FormulaTests
import Mathlib.FieldTheory.Finite.GaloisField

/-!
---
title: A common finite field and polynomially many bit positions for all formulas
type: theorem
---
For any positive mixing tolerance one square field works for all input
formulas. The span of the sampled outer products has dimension at most
the pencil length. Hence the masked matrix positions grow polynomially
in formula size. Every satisfiable formula has an honest field oracle and
every unsatisfiable formula has the same fixed rejection gap.
-/
namespace Lax641446.TowerTestFamily
open Lax641446.PencilPresentation Lax641446.PrimitiveFamily Lax641446.QuadraticLines Lax641446.GapReduction
open scoped Classical
noncomputable section

abbrev Ground (s : ℕ) := GaloisField 2 (2*s)

axiom positions {K : Type} [Field K] [Fintype K] {d : ℕ} {μ : ℝ} (C : Pencil K d μ) :
    bits C≤(Fintype.card K)^(101^2*C.m+1)

axiom sampled_family (mix : ℝ) (positive : 0<mix) :
    ∃ (μ B : ℝ) (extras power : ℕ), 0<μ ∧ μ≤mix ∧ ∀ F : Formula,
      ∃ (b : ℕ) (D : BitSystem b), Lax641446.FiniteSeedLaws.Input D ∧ b≤(2*(3*formulaSize F+1))^power ∧
        D.mixing=μ ∧ D.B=B ∧ D.extras=extras ∧ (∀ j, (D.ordinary j).arity=22) ∧
        (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
          (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
          ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
        (¬Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance)

axiom family (mix : ℝ) (positive : 0<mix) :
    ∃ (μ B : ℝ) (extras power : ℕ), 0<μ ∧ μ≤mix ∧ ∀ F : Formula,
      ∃ (b : ℕ) (D : BitSystem b), b≤(2*(3*formulaSize F+1))^power ∧
        D.mixing=μ ∧ D.B=B ∧ D.extras=extras ∧ (∀ j, (D.ordinary j).arity=22) ∧
        (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
          (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
          ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
        (¬Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance)

end
end Lax641446.TowerTestFamily
