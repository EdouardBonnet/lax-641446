import Lax641446.RationalTables
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
---
title: Numerical score experiments and their finite outcomes
type: construction
---
A rational discrete seed selects a numerical pattern and a map from its local outcomes
to keys. Integrating the mass of each outcome cell gives the real table entries.
The resulting finite law integrates every function of the key exactly.
-/

namespace Lax641446.NumericalExperiments

open MeasureTheory Lax641446.RationalTables
noncomputable section

structure Template (keys : ℕ) where
  seeds : ℕ
  patterns : ℕ
  slots : ℕ
  dimension : ℕ
  seed : Fin seeds → ℚ
  nonnegative : ∀ s, 0 ≤ seed s
  normalized : ∑ s, seed s = 1
  pattern : Fin seeds → Fin patterns
  law : Fin patterns → Measure (Fin dimension → ℝ)
  finite : ∀ t, IsFiniteMeasure (law t)
  outcome : Fin patterns → (Fin dimension → ℝ) → Fin slots
  measurable : ∀ t, Measurable (outcome t)
  key : Fin seeds → Fin slots → Fin keys

namespace Template

variable {k : ℕ} (X : Template k)

def experiment : Experiment k where
  seeds := X.seeds
  patterns := X.patterns
  slots := X.slots
  seed := X.seed
  seed_nonneg := X.nonnegative
  seed_total := X.normalized
  pattern := X.pattern
  key := X.key
  entry t j := (X.law t).real ((X.outcome t) ⁻¹' {j})
  entry_nonneg _ _ := ENNReal.toReal_nonneg

def result (s : Fin X.seeds) (x : Fin X.dimension → ℝ) := X.key s (X.outcome (X.pattern s) x)

def average (f : Fin X.seeds → (Fin X.dimension → ℝ) → ℝ) :=
  ∑ s, (X.seed s : ℝ) * ∫ x, f s x ∂(X.law (X.pattern s))

axiom integrate (u : Fin k → ℝ) :
    X.average (fun s x => u (X.result s x)) = ∑ i, X.experiment.law i * u i

end Template
end
end Lax641446.NumericalExperiments
