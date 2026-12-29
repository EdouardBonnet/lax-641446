import Lax641446.MatrixTape

/-!
---
title: Iterating polynomial-time field matrix updates on a bounded tape
type: construction
---
Keep the input, a unary counter and the current rectangular array.
An update may use the counter and any entries in the rectangle.
Its result there must be independent of values outside the rectangle.
The tape length bound holds at every intermediate step.
-/
namespace Lax641446.MatrixIteration
open Lax641446.SpanWriters Lax641446.GapReduction Lax641446.MatrixEncoding

abbrev Grid (K : Type) := ℕ → ℕ → K
abbrev Step (K : Type) := BitString → ℕ → Grid K → Grid K

def agree {K : Type} (n m : ℕ) (A B : Grid K) := ∀ i < n, ∀ j < m, A i j=B i j

def applySteps {K : Type} (init : Table K) (step : Step K) (z : BitString) : ℕ → Grid K
  | 0 => init z
  | t+1 => step z t (applySteps init step z t)

axiom run {K : Type} [Field K] [Fintype K] {q : ℕ} (e : Fin q ≃ K)
    (n m k : BitString → ℕ) (init : Table K) (step : Step K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (hk : Polytime id unary k)
    (first : Reads e init)
    (locality : ∀ z t A B, agree (n z) (m z) A B → agree (n z) (m z) (step z t A) (step z t B))
    (next : ∀ (u : BitString → BitString) (i : BitString → ℕ) (A : Table K),
      Polytime id id u → Polytime id unary i → Reads e A → Reads e (fun z => step (u z) (i z) (A z))) :
    ∃ B : Table K, Reads e B ∧ ∀ z, agree (n z) (m z) (B z) (applySteps init step z (k z))

end Lax641446.MatrixIteration
