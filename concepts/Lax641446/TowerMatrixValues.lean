import Lax641446.TowerGroundMatrix
import Lax641446.TowerZeroCount

/-!
---
title: Evaluating each coefficient column on a rational tuple
type: construction
---
The list gives the residues of the generators, newest first and
base last. At these points the common denominator is nonzero.
The value of a section is a dot product over the finite field.
-/
namespace Lax641446.TowerMatrixValues
open Lax641446.TowerField Lax641446.TowerZeroCount Lax641446.TowerPackedColumns
variable {F K : Type} [Field F] [Field K] [Algebra F K] {r n w : ℕ}

def entry (r n H w : ℕ) (v : Fin (n+1) → F) (a : Fin (r^n*w)) :=
  let z := decode r n w a
  let t := v (Fin.last n)
  (t^z.2.val / (t^r-t)^H) * ∏ i : Fin n, v i.castSucc ^ (z.1 i).val

def evaluate (r n H w : ℕ) (v : Fin (n+1) → F) (x : Fin (r^n*w) → F) :=
  ∑ a, x a * entry r n H w v a

axiom formula [Fintype F] [CharP F 2] (s n H w : ℕ) (L : Level K (2^s) n)
    (D : Atlas F s n L) (x : Fin ((2^s)^n*w) → F) (j : Positions F s n) :
    residue D (sectionAt L H x) j =
      algebraMap F K (evaluate (2^s) n H w (D.tuple j) x)

end Lax641446.TowerMatrixValues
