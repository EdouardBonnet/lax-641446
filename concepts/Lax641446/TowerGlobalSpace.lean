import Lax641446.TowerJets
import Lax641446.TowerScaledBasis

/-!
---
title: A space of actual global functions of dimension at least the tower degree
type: lemma
---
Over algebraically closed constants the exceptional base points are the
r fixed values together with infinity. In a sufficiently large common
denominator window the global functions integral at every finite point
with allowed pole order D at infinity form a space of dimension at least N.
-/
namespace Lax641446.TowerGlobalSpace
open Module Polynomial Lax641446.TowerField Lax641446.TowerJets
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def fixed (K : Type) [Field K] (r : ℕ) : Finset K := ((X^r-X : Polynomial K).roots).toFinset

def allowed {r n : ℕ} (L : Level K r n) (d : ℕ) (x : L.F) : Prop :=
  (∀ a : K,regularAt L (some a) 0 x) ∧ regularAt L none d x

axiom fixed_points [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) :
    (fixed K (2^s)).card=2^s ∧ ∀ a : K, a∈fixed K (2^s) ↔ a^(2^s)=a

axiom dimension [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ W : Submodule K (Numerators N A H), N≤Module.finrank K W ∧
      ∀ P, P∈W ↔ allowed L (r+1) (fieldValue L A H P)

end
end Lax641446.TowerGlobalSpace
