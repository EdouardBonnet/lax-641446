import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.Roots

/-!
---
title: Rational evaluation tuples in the additive tower
type: lemma
---
In the square field with r squared elements, the image and kernel of
the additive polynomial X to the r plus X coincide and have r elements.
Each base outside the kernel has exactly r successors outside the
kernel under the Garcia–Stichtenoth recurrence.
-/

namespace Lax641446.TowerPoints
open scoped Classical BigOperators
noncomputable section
variable (K : Type) [Field K] [Fintype K] [CharP K 2]

def trace (s : ℕ) : K →+ K := (iterateFrobenius K 2 s).toAddMonoidHom + AddMonoidHom.id K

def rhs (s : ℕ) (x : K) := x^(2^s+1) / trace K s x
def good (s : ℕ) := Finset.univ.filter (fun x : K => trace K s x ≠ 0)
def successors (s : ℕ) (x : K) := Finset.univ.filter (fun y : K => trace K s y=rhs K s x)

/-- Tuples list the most recent coordinate first. Level zero is the base field coordinate. -/
def tuples (s : ℕ) : ℕ → Finset (List K)
  | 0 => (good K s).image (fun x => [x])
  | n+1 => (tuples s n).biUnion (fun xs => (successors K s (xs.headD 0)).image (fun y => y::xs))

axiom split (s : ℕ) (positive : 0 < s) (size : Fintype.card K = (2^s)^2) :
    (good K s).card = Fintype.card K-2^s ∧ ∀ x∈good K s,
    (successors K s x).card = 2^s ∧ successors K s x ⊆ good K s

axiom count (s : ℕ) (positive : 0 < s) (size : Fintype.card K = (2^s)^2) (n : ℕ) :
    (tuples K s n).card = (Fintype.card K-2^s)*(2^s)^n

end
end Lax641446.TowerPoints
