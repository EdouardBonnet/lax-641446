import Lax641446.TowerTestFamily
import Lax641446.RareConjunction
import Lax641446.PresentedTrials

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

/-- Numerical data shared by the score experiments for every input formula. -/
structure Common where
  power : ℕ
  queries : ℕ
  length : ℕ
  modes : ℕ
  hit : ℝ
  least : ℝ
  tolerance : ℝ
  error : ℝ
  length_ge : 4 ≤ length
  modes_pos : 0 < modes
  hit_pos : 0 < hit
  hit_one : hit ≤ 1
  hit_rational : ∃ r : ℚ, (r:ℝ)=hit
  least_pos : 0 < least
  least_one : least ≤ 1
  least_rational : ∃ r : ℚ, (r:ℝ)=least
  tolerance_pos : 0 < tolerance
  tolerance_small : tolerance ≤ 1/10^8
  error_pos : 0 < error

/-- Formula-specific predicate laws and a sampler using the common number of queries. -/
structure Presentation (C : Common) (mix lower upper bound : ℝ) (F : Lax641446.GapReduction.Formula) where
  bits : ℕ
  D : BitSystem bits
  M : Tests bits
  sampler : Lax641446.PresentedTrials.Sampler M C.queries
  publicSeeds : Lax641446.PresentedTrials.UniformSeeds sampler
  seed_laws : Lax641446.FiniteSeedLaws.Input D
  polynomial : bits ≤ (2*(3*Lax641446.GapReduction.formulaSize F+1))^C.power
  mixing : D.mixing ≤ mix
  source : M.system=system D
  length_eq : M.context+1=C.length
  modes_eq : Lax641446.ScorePathMenu.modes M=C.modes
  hit_eq : M.p=C.hit
  floor : ∀ v, 0<Lax641446.WidthThreshold.target M v → C.least≤Lax641446.WidthThreshold.target M v
  rational_target : ∀ v, ∃ r : ℚ, (r:ℝ)=Lax641446.WidthThreshold.target M v
  lower_eq : M.lower=lower
  upper_eq : M.upper=upper
  bound_eq : M.bound=bound
  tolerance_eq : M.tolerance=C.tolerance
  error_eq : M.error=C.error
  parameters : Nonempty (Parameters M)
  slack : ∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*C.tolerance<Lax641446.FormulaTests.tolerance
  yes : Lax641446.GapReduction.Satisfiable F → ∃ f : D.questions.space → D.questions.K,
    (∀ x h, 0<D.questions.directions.weight h → Lax641446.QuadraticLines.Line f x h) ∧
    ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))
  no : ¬Lax641446.GapReduction.Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance

axiom presentations (mix lower upper bound : ℝ) (hm : 0<mix) (hl : 0<lower) (hu : 0≤upper) :
    ∃ C : Common, ∀ F, Nonempty (Presentation C mix lower upper bound F)

end Lax641446.ScoreTestParameters
