import Lax641446.TableWriters

/-!
---
title: Polynomial-time bounded sums and products over the fixed field
type: construction
---
Count how often each field value occurs in the bounded loop. In a
sum reduce these counts modulo the characteristic. For a product,
test for zero separately and reduce the other counts modulo the
order of the multiplicative group.
-/
namespace Lax641446.FieldLoops
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TableWriters
variable {K : Type} [Field K] [Fintype K] {q : ℕ}

def code (e : K ≃ Fin q) (v : K) := unary (e v).val

axiom loops {K : Type} [Field K] [Fintype K] {q : ℕ} [CharP K 2] (e : K ≃ Fin q) (n : BitString → ℕ) (f : BitString → ℕ → K)
    (length : Polytime id unary n) (body : Polytime oneIndex (code e) (fun p => f p.1 p.2)) :
    Polytime id (code e) (fun z => ∑ i ∈ Finset.range (n z), f z i) ∧
    Polytime id (code e) (fun z => ∏ i ∈ Finset.range (n z), f z i)

end Lax641446.FieldLoops
