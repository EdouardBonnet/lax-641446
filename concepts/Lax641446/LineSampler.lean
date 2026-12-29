import Lax641446.ComputedTests

/-!
---
title: Polynomial-time sampling of the binary line test
type: construction
---
Number the origin, the pencil column and the two fixed-size field
vectors independently. The query at a fixed time is an affine
combination of the origin and the resulting rank-one direction.
The line acceptance predicate depends only on the fixed field.
-/
namespace Lax641446.LineSampler
open Lax641446.GapReduction Lax641446.TargetWriters Lax641446.DemandWriters
open Lax641446.ComputedTests Lax641446.FieldQuestions Lax641446.BlockLayout
open Lax641446.RankWalk Lax641446.TowerComputedPencil Lax641446.FormulaAddresses
noncomputable section
open scoped Classical

abbrev Coeff (K : Type) := Vec K (Fintype.card Groups) × Vec K (Fintype.card Groups)

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}

abbrev Seed (e : Fin q ≃ K) (s : ℕ) (F : Formula) :=
  Lax641446.BlockIndex.Mat e s F × Fin (sizeOfList e s (width F)) × Coeff K

abbrev test (D : Data e s μ) (F : Formula) :=
  binary (present D F) D.bit (lineTest (present D F))

def slots (K : Type) [Field K] [Fintype K] := Fintype.card (Fin (Fintype.card K) × Kˣ)

axiom sampler (D : Data e s μ) :
    ∃ P : Draws (slots K), ∀ F, Sampled P (encodeFormula F) (test D F)

end
end Lax641446.LineSampler
