import Lax641446.SpanWriters
import Lax641446.TowerComputedPencil
import Lax641446.ClauseTableWriters

/-!
---
title: Polynomial enumeration and labels for the actual tower matrix span
type: construction
---
At the first tower level reaching the address width, the number of
coefficient vectors is polynomial in the formula size. Extracting
the formula from a longer seed tape allows several target matrices
to share the same numbering.
-/
namespace Lax641446.TowerSpanWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.SpanWriters
open Lax641446.FormulaAddresses Lax641446.TowerComputedPencil Lax641446.RankWalk

def length (q s d : ℕ) := (q-2^s)*(2^s)^(level s d)

axiom parameters (q s : ℕ) (pos : 0<s) :
    ∃ d m : BitString → ℕ, Polytime id unary d ∧ Polytime id unary m ∧
      Polytime id unary (fun z => q^(m z)) ∧
      ∀ F, d (encodeFormula F)=width F ∧ m (encodeFormula F)=length q s (width F) ∧
        q^(m (encodeFormula F))≤(2*(3*formulaSize F+1))^(q*(q-2^s)*2^s)

axiom labels {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (p : Table K) (hp : Reads e p)
    (columns : ∀ F (t : Fin (sizeOfList e s (width F))) (i : Fin (width F)),
      p (encodeFormula F) t i=compute e s (width F) t i) :
    ∃ (n : BitString → ℕ) (num : ∀ F, span (compute e s (width F)) ≃ Fin (n (encodeFormula F))),
      Polytime id unary n ∧
      ∀ (src : BitString → BitString) (_source : Polytime id id src) (M : Table K) (_ : Reads e M),
        ∃ out : BitString → ℕ, Polytime id unary out ∧
          ∀ z F, src z=encodeFormula F → ∀ A : span (compute e s (width F)),
            (∀ i j : Fin (width F), A.val i j=M z i j) → out z=(num F A).val

end Lax641446.TowerSpanWriters
