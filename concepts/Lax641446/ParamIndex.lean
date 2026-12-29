import Lax641446.ExpressionReaders

/-!
---
title: Numbering the auxiliary inputs to every matrix test
type: construction
---
The invariance sampler fixes exactly one block at zero. Omit that
coordinate when numbering its parameters. The other parameter
spaces are empty tuples, single banks or pairs of banks.
-/
namespace Lax641446.ParamIndex
open Lax641446.GapReduction Lax641446.FiniteIndex Lax641446.MatrixQuestions
open Lax641446.ComputedTests Lax641446.ExpressionReaders
open scoped Classical

axiom build {K : Type} [Field K] [Fintype K] [CharP K 2] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}
    (D : Data e s μ) (t : Kind K) :
    ∃ C : Code (fun F => Param e s F t), ∀ {α : Type} (c : α → BitString)
      (F : α → Formula), Polytime c encodeFormula F → ∀ v : ∀ x, Param e s (F x) t,
        Reads C c F v → Read c F e s t v

end Lax641446.ParamIndex
