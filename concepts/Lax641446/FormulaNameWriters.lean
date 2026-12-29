import Lax641446.FormulaAddresses
import Lax641446.TableWriters
import Lax641446.ClauseGates

/-!
---
title: Reading signed literals and their first occurrences in polynomial time
type: construction
---
A variable number can have as many bits as the input. Keep its name
in binary while scanning the literal list. The first equal name
gives a short address independent of the number of bits in the name.
-/
namespace Lax641446.FormulaNameWriters
open Lax641446.FormulaAddresses Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.TableWriters Lax641446.ClauseGates

def literalsOf (F : Formula) := F.flatMap fun c => [c.first,c.second,c.third]

structure Reader where
  first : BitString → ℕ → ℕ
  sign : BitString → ℕ → Bool
  first_time : Polytime oneIndex unary (fun p => first p.1 p.2)
  sign_time : Polytime oneIndex encodeBool (fun p => sign p.1 p.2)

def Correct (R : Reader) (F : Formula) :=
  ∀ i (hi : i < (literalsOf F).length),
    let l := (literalsOf F)[i]
    R.first (encodeFormula F) i = (names F).idxOf l.index ∧
      R.sign (encodeFormula F) i = l.positive

axiom read : ∃ R : Reader, ∀ F, Correct R F

axiom entry (R : Reader) (F : Formula) (h : Correct R F)
    (j : ℕ) (hj : j < F.length) (i : Fin 3) :
    let t := 3*j+i.val
    (Finset.univ.filter fun k : Fin (width F) => (R.first (encodeFormula F) t).testBit k.val) =
      positions (address F) F[j] i ∧ (!R.sign (encodeFormula F) t) = pattern F[j] i

end Lax641446.FormulaNameWriters
