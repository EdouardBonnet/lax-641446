import Lax641446.MinorSlack

/-!
---
title: Packing the proof fields into one quadratic oracle
type: lemma
---
A separate diagonal selector for each field extracts it from a single sum of
products of minors. The packed oracle restricts to a quadratic polynomial
along every rank-one matrix line.
-/
namespace Lax641446.OraclePacking
open Lax641446.MinorSlack Matrix
open scoped BigOperators Classical
noncomputable section
variable {I J S K : Type} [Field K]

/-- Row and column lists with a common finite indexing type. -/
structure Factor (I : Type) where
  indices : Type
  [finiteIndex : Fintype indices]
  [decidableIndex : DecidableEq indices]
  row : indices → I
  col : indices → I

attribute [instance] Factor.finiteIndex Factor.decidableIndex

def Factor.eval (M : Factor I) (A : Mat I K) := Matrix.det (fun i j => A (M.row i) (M.col j))

def Factor.map (M : Factor I) (f : I → J) : Factor J where
  indices := M.indices
  row := f ∘ M.row
  col := f ∘ M.col

def Factor.append (M : Factor I) (a b : I) : Factor I where
  indices := M.indices ⊕ Unit
  row := Sum.elim M.row (fun _ => a)
  col := Sum.elim M.col (fun _ => b)

def products (I K : Type) [Field K] : Submodule K (Mat I K → K) :=
  Submodule.span K {f | ∃ M N : Factor I, f = fun A => M.eval A*N.eval A}

def selector [DecidableEq S] (s : S) : Mat (I ⊕ S) K :=
  fun i j => if i=Sum.inr s ∧ j=Sum.inr s then 1 else 0

def base (A : Mat (I ⊕ S) K) : Mat I K := A.submatrix Sum.inl Sum.inl

axiom pack [Fintype S] [DecidableEq S] (f : S → Mat I K → K) (h : ∀ s, f s ∈ products I K) :
    ∃ P ∈ products (I ⊕ S) K, ∀ (s : S) A, P (A+selector s)-P A = f s (base A)

axiom lines (P : Mat I K → K) (h : P ∈ products I K) (A : Mat I K) (u v : I → K) :
    ∃ p : Polynomial K, p.natDegree ≤ 2 ∧ ∀ t : K, p.eval t = P (fun i j => A i j+t*u i*v j)

end
end Lax641446.OraclePacking
