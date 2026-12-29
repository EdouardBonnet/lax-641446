import Lax641446.ParamIndex

/-!
---
title: Uniform polynomial-time samplers for the non-line tests
type: construction
---
Each seed numbers the chosen auxiliary input and the uniform base
matrix. The truth table ranges over a fixed finite set of bit
vectors. Decode their masks and check the matrix discrepancy using
the same parameters and base as for the queries.
-/
namespace Lax641446.ExtraSampler
open Lax641446.GapReduction Lax641446.TargetWriters Lax641446.DemandWriters
open Lax641446.ComputedTests Lax641446.FieldQuestions Lax641446.BlockIndex
open Lax641446.TowerComputedPencil Lax641446.FormulaAddresses
open Lax641446.ExpressionReaders Lax641446.MatrixQuestions
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [CharP K 2] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}

abbrev Seed (e : Fin q ≃ K) (s : ℕ) (t : Kind K) (F : Formula) := Param e s F t × Mat e s F

abbrev test (D : Data e s μ) (t : Kind K) (F : Formula) :=
  binary (present D F) D.bit (questions (present D F) _ (D.standard F) ⟨0,Nat.succ_pos _⟩
    (Equiv.refl _) F (address F) t)

def slots (K : Type) [Field K] [Fintype K] := Fintype.card (Fin 22 × Kˣ)

axiom sampler (D : Data e s μ) (t : Kind K) :
    ∃ P : Draws (slots K), ∀ F, Sampled P (encodeFormula F) (test D t F)

end
end Lax641446.ExtraSampler
