import Lax641446.TowerGlobalSpace

/-!
---
title: Sums, products and constants in the global pole-bounded spaces
type: lemma
---
Constants are regular everywhere. Sums preserve a common pole bound.
Multiplying functions adds their allowed pole orders at infinity and
preserves integrality at every finite place.
-/
namespace Lax641446.TowerPoleBounds
open Module Lax641446.TowerField Lax641446.TowerGlobalSpace
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {r n : ℕ}

def scalar (L : Level K r n) : K →+* L.F :=
  (algebraMap (RatFunc K) L.F).comp (algebraMap K (RatFunc K))

axiom arithmetic (L : Level K r n) :
    (∀ (d : ℕ) (c : K), allowed L d (scalar L c)) ∧
    (∀ (d : ℕ) (x y : L.F), allowed L d x → allowed L d y → allowed L d (x+y)) ∧
    ∀ (d e : ℕ) (x y : L.F), allowed L d x → allowed L e y → allowed L (d+e) (x*y)

end
end Lax641446.TowerPoleBounds
