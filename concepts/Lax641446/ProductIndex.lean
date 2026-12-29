import Lax641446.FiniteIndex

/-!
---
title: Numbering independent draws with unequal seed counts
type: construction
---
A fixed finite menu can use a different polynomial seed bound in
each coordinate. Number the product so that every coordinate can
be recovered on any tape from which the input formula is readable.
-/
namespace Lax641446.ProductIndex
open Lax641446.GapReduction Lax641446.FiniteIndex

def Products (I : Type) := ∀ (X : I → Formula → Type) (B : ∀ i, Code (X i)),
    ∃ C : Code (fun F => ∀ i, X i F), ∀ {α : Type} (c : α → BitString) (F : α → Formula),
      Polytime c encodeFormula F → ∀ v : ∀ x i, X i (F x),
        Reads C c F v ↔ ∀ i, Reads (B i) c F (fun x => v x i)

axiom build (I : Type) [Finite I] : Products I

end Lax641446.ProductIndex
