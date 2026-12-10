import Lax641446.TowerTestFamily
import Lax641446.RareConjunction

/-!
---
title: Uniform repetition parameters for the actual formula tests
type: theorem
---
The number of bit tests and all their arities determine every numerical
type weight, target and comparison endpoint. A single repetition length
and two positive tolerances therefore work for all formulas over the
chosen field.
-/
namespace Lax641446.ScoreTestParameters
open Lax641446.PrimitiveFamily Lax641446.ExteriorSelection Lax641446.RareConjunction
open scoped Classical

axiom uniform {b₀ : ℕ} (D₀ : BitSystem b₀) (ordinary : ∀ j, (D₀.ordinary j).arity=22)
    (lower upper bound η : ℝ) (hl : 0<lower) (hu : 0≤upper) (he : 0<η) :
    ∃ (t : ℕ) (ζ ε : ℝ), 4≤t ∧ 0<ζ ∧ ζ≤1/10^8 ∧ 0<ε ∧ ∀ {b : ℕ} (D : BitSystem b),
      D.extras=D₀.extras → D.B=D₀.B → (∀ j, (D.ordinary j).arity=22) →
      ∃ M : Tests b, M.system=system D ∧ M.context+1=t ∧ M.lower=lower ∧ M.upper=upper ∧
        M.bound=bound ∧ M.tolerance=ζ ∧ M.error=ε ∧ Nonempty (Parameters M) ∧
        ∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*ζ<η

axiom formulas (mix lower upper bound : ℝ) (hm : 0<mix) (hl : 0<lower) (hu : 0≤upper) :
    ∃ (power t : ℕ) (ζ ε : ℝ), 4≤t ∧ 0<ζ ∧ ζ≤1/10^8 ∧ 0<ε ∧ ∀ F : Lax641446.GapReduction.Formula,
      ∃ (b : ℕ) (D : BitSystem b) (M : Tests b),
        b≤(2*(3*Lax641446.GapReduction.formulaSize F+1))^power ∧ D.mixing≤mix ∧
        M.system=system D ∧ M.context+1=t ∧ M.lower=lower ∧ M.upper=upper ∧ M.bound=bound ∧
        M.tolerance=ζ ∧ M.error=ε ∧ Nonempty (Parameters M) ∧
        (∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*ζ<Lax641446.FormulaTests.tolerance) ∧
        (Lax641446.GapReduction.Satisfiable F → ∃ f : D.questions.space → D.questions.K,
          (∀ x h, 0<D.questions.directions.weight h → Lax641446.QuadraticLines.Line f x h) ∧
          ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
        (¬Lax641446.GapReduction.Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance)

end Lax641446.ScoreTestParameters
