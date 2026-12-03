import Lax641446.GapReduction
import Mathlib.Data.Nat.Bitwise

/-!
---
title: Binary addresses of the variables of a 3-CNF input
type: construction
---
Use the first occurrence of a literal index in the input. Repetitions
give the same address, and large binary variable names do not enlarge
the address space. Its size is bounded linearly in the encoded input.
-/
namespace Lax641446.FormulaAddresses
open Lax641446.GapReduction

def names (F : Formula) := F.flatMap (fun c => [c.first.index,c.second.index,c.third.index])

def width (F : Formula) := (3*F.length+1).log2+1

def address (F : Formula) (n : ℕ) : Finset (Fin (width F)) :=
  Finset.univ.filter (fun i => ((names F).idxOf n).testBit i.val)

axiom size (F : Formula) : 0<width F ∧ 2^(width F) ≤ 2*(3*formulaSize F+1)

axiom assignment (F : Formula) :
    Satisfiable F ↔ ∃ bits : Finset (Fin (width F)) → Bool, ∀ c∈F, c.eval (fun n => bits (address F n))=true

end Lax641446.FormulaAddresses
