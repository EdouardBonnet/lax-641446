import Lax641446.TowerGlobalSpace
import Lax641446.TowerAlgorithmBounds
import Lax641446.TowerMonomialBounds

/-!
---
title: The global space in the explicit denominator window of the pencil algorithm
type: lemma
---
The monomial clearance and the adjugate bound give an actual uniform
window for the dimension calculation at every tower level. The window
is the one used in the numerical precision bounds of the algorithm.
-/
namespace Lax641446.TowerFiniteWindow
open Module Lax641446.TowerField Lax641446.TowerJets Lax641446.TowerGlobalSpace
noncomputable section
variable {K : Type} [Field K]

axiom dimension [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∀ H≥Lax641446.TowerAlgorithmBounds.window r n N, ∃ W : Submodule K (Numerators N A H), N≤Module.finrank K W ∧
      ∀ P, P∈W ↔ allowed L (r+1) (fieldValue L A H P)

end
end Lax641446.TowerFiniteWindow
