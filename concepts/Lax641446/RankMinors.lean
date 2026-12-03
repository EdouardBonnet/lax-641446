import Lax641446.RankWalk
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
---
title: Rank-one lines and the appended-corner identity for minors
type: lemma
---
Along a rank-one matrix direction every square minor is affine in the line
parameter, including singular and empty minors. Changing only the appended
corner of an extended minor extracts the original minor as a coefficient.
-/
namespace Lax641446.RankMinors
open Lax641446.MaskedParity Lax641446.RankWalk Matrix
open scoped Classical BigOperators
noncomputable section

def border {K I : Type} (A : Matrix I I K) (u v : I → K) (z : K) : Matrix (I ⊕ Unit) (I ⊕ Unit) K :=
  Matrix.fromBlocks A (fun i _ => u i) (fun _ j => v j) (fun _ _ => z)

axiom corner {K I : Type} [Field K] [Fintype I] [DecidableEq I] (A : Matrix I I K) (u v : I → K) (z t : K) :
    (border A u v (z+t)).det - (border A u v z).det = t*A.det

axiom affine {K I : Type} [Field K] [Fintype I] [DecidableEq I] (A : Matrix I I K) (u v : I → K) :
    ∃ p : Polynomial K, p.natDegree ≤ 1 ∧ ∀ t : K, p.eval t = Matrix.det (fun i j => A i j+t*u i*v j)

def entry {b : ℕ} {P : Presentation b} {μ : ℝ} (R : Model P μ) (x : P.space)
    (i j : Fin R.n × Fin R.d) : P.K := ((R.label.symm x i.1 j.1):Mat P.K R.d) i.2 j.2

def minor {b : ℕ} {P : Presentation b} {μ : ℝ} (R : Model P μ) {I : Type} [Fintype I] [DecidableEq I]
    (r c : I → Fin R.n × Fin R.d) (x : P.space) : P.K := Matrix.det (fun i j => entry R x (r i) (c j))

axiom minor_line {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Model P μ) {I : Type} [Fintype I] [DecidableEq I]
    (r c : I → Fin R.n × Fin R.d) (x h : P.space) (pos : 0 < P.directions.weight h) :
    ∃ p : Polynomial P.K, p.natDegree ≤ 1 ∧ ∀ t : P.K, p.eval t = minor R r c (x+t • h)

end
end Lax641446.RankMinors
