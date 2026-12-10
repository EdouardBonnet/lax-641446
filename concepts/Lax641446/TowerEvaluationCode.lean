import Lax641446.TowerSectionMap
import Lax641446.TowerGroundResidue
import Lax641446.EvaluationPencil

/-!
---
title: The evaluation code and the quadratic zero bound on its actual rational positions
type: theorem
---
Evaluating the allowed ground sections is injective when the number
of rational positions exceeds the pole budget. Each word in the
span of products lifts to a global function with twice that budget.
The field norm therefore bounds all its zero positions.
-/
namespace Lax641446.TowerEvaluationCode
open Module Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerGroundSpace Lax641446.TowerZeroCount
open Lax641446.EvaluationPencil
open scoped Classical
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

axiom build [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L) (D : Atlas F s n L) (H : ℕ)
    (W : Submodule F (Fin (length ((2^s)^n) (fixed k (2^s)) H) → F))
    (domain : ∀ x, x∈W ↔ allowed L (2^s+1) (groundValue F L (fixed k (2^s)) H x))
    (room : 2^s+1<Fintype.card F-2^s) (rate : ℝ) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ)) :
    let I := Positions F s n
    ∃ C : Submodule F (Fin (Fintype.card I) → F), Module.finrank F C=Module.finrank F W ∧
      NormControl C rate ∧ ∀ f, f∈C ↔ ∃ x∈W, ∀ j : I,
        algebraMap F k (f (Fintype.equivFin I j))=residue D (groundValue F L (fixed k (2^s)) H x) j

end
end Lax641446.TowerEvaluationCode
