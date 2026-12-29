import Lax641446.ScoreKeys
import Lax641446.MatrixEncoding

/-!
---
title: Polynomial-time numbering of semantic keys
type: construction
---
Encode an absent query by 0 and a present query by its index plus 1.
For fixed arity and grid size, polynomial-time readers for these
integers and a truth table suffice to number the function it represents.
All descriptions of that function receive the same index.
-/

namespace Lax641446.KeyWriters
open Lax641446.ScoreKeys Lax641446.MatrixEncoding Lax641446.GapReduction
noncomputable section
open scoped Classical

abbrev RowTable (a g : ℕ) := Cube a → Fin g
def name {b : ℕ} (x : Option (Fin b)) := ((finSuccEquiv b).symm x).val
def table {a g : ℕ} (t : RowTable a g) := (Fintype.equivFin _ t).val

structure Reader (a g : ℕ) where
  size : ℕ → ℕ
  lookup : ℕ → (Fin a → ℕ) → ℕ → ℕ
  number : ∀ b, Key b a g ≃ Fin (size b)
  correct : ∀ b (n : Names b a) (t : RowTable a g),
    lookup b (fun i => name (n i)) (table t) =
      (number b ⟨evaluate (n,t),⟨(n,t),rfl⟩⟩).val
  count_time : ∀ b, Polytime id unary b → Polytime id unary (fun z => size (b z))
  lookup_time : ∀ b (n : BitString → Fin a → ℕ) t, Polytime id unary b →
    (∀ i, Polytime id unary (fun z => n z i)) → Polytime id unary t →
    Polytime id unary (fun z => lookup (b z) (n z) (t z))

axiom numbering (a g : ℕ) (hg : 0 < g) : Nonempty (Reader a g)

end
end Lax641446.KeyWriters
