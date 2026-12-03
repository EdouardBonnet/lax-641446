import Lax641446.RankMinors

/-!
---
title: Reducing products of principal minors to the three slack forms
type: lemma
---
A linear combination of products of principal minors that vanishes at every
Boolean diagonal is a linear combination of the permitted residuals. Their
two determinant factors are arbitrary square minors, including empty minors.
-/

namespace Lax641446.MinorSlack
open Matrix
open scoped Classical BigOperators
noncomputable section
variable {I K : Type} [Field K]
abbrev Mat (I K : Type) := Matrix I I K

structure Minor (I : Type) where
  size : ℕ
  row : Fin size ↪ I
  col : Fin size ↪ I

def Minor.eval (M : Minor I) (A : Mat I K) : K := Matrix.det (fun i j => A (M.row i) (M.col j))

def principal [DecidableEq I] (s : Finset I) (A : Mat I K) : K := Matrix.det (fun (i j : s) => A i j)

def diagonal [DecidableEq I] (s : Finset I) : Mat I K := Matrix.diagonal (fun i => if i∈s then 1 else 0)

inductive Form (I : Type) where
  | off (i j : I) (ne : i≠j)
  | offDiag (i j : I) (ne : i≠j)
  | boolean (i : I)

def Form.eval (g : Form I) (A : Mat I K) : K := match g with
  | .off i j _ => A i j
  | .offDiag i j _ => A i j*(A i i-1)
  | .boolean i => A i i ^ 2 - A i i

def residual (I K : Type) [Field K] : Submodule K (Mat I K → K) :=
  Submodule.span K {f | ∃ (g : Form I) (M N : Minor I), f = fun A => g.eval A * M.eval A * N.eval A}

/-- Extend a table on the Boolean diagonals by a linear combination of principal minors. -/
axiom interpolate [DecidableEq I] [Fintype I] (table : Finset I → K) :
    ∃ c : Finset I → K, ∀ S, ∑ s, c s * principal s (diagonal S) = table S

axiom reduce [DecidableEq I] (s t : Finset I) :
    (fun A : Mat I K => principal s A*principal t A - principal (s∪t) A) ∈ residual I K

axiom slack [DecidableEq I] [Fintype I] {J : Type} [Fintype J] (c : J → K) (u v : J → Finset I)
    (vanish : ∀ S : Finset I, ∑ j, c j*principal (u j) (diagonal S)*principal (v j) (diagonal S) = 0) :
    (fun A : Mat I K => ∑ j, c j*principal (u j) A*principal (v j) A) ∈ residual I K

end
end Lax641446.MinorSlack
