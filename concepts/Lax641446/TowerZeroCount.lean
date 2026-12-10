import Lax641446.TowerGlobalNorm
import Lax641446.TowerRationalFiber

/-!
---
title: Counting all vanishing rational evaluations of an actual tower function
type: lemma
---
A rational evaluation tuple supplies a complete split branch over its
base value. Each vanishing residue contributes one to the multiplicity
of that point in the field norm. The total zero count of a nonzero
function is at most its pole allowance times the tower degree.
-/
namespace Lax641446.TowerZeroCount
open Module Polynomial Lax641446.TowerField Lax641446.TowerGoodFiber Lax641446.TowerRationalFiber
open Lax641446.TowerParameter Lax641446.TowerIntegral Lax641446.TowerGlobalSpace Lax641446.TowerGlobalNorm Lax641446.TowerNormPolynomial
open scoped BigOperators Classical
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

abbrev Positions (F : Type) [Field F] [Fintype F] [CharP F 2] (s n : ℕ) :=
  Bases F s × Points (2^s) n

structure Atlas (F : Type) [Field F] [Fintype F] [CharP F 2] {k : Type} [Field k] [Algebra F k]
    (s n : ℕ) (L : Level k (2^s) n) where
  branch : Positions F s n → L.F →+* LaurentSeries k
  tuple : Positions F s n → Fin (n+1) → F
  distinct : Function.Injective (fun j => List.ofFn (tuple j))
  coverage : Finset.univ.image (fun j => List.ofFn (tuple j))=Lax641446.TowerPoints.tuples F s n
  initial : ∀ j,tuple j (Fin.last n)=(j.1:F)
  generators : ∀ j i, ∃ z : PowerSeries k,
    z.constantCoeff=algebraMap F k (tuple j i) ∧ branch j (L.x i)=incl k z
  scalars : ∀ j c,branch j (algebraMap (RatFunc k) L.F c)=chart k (algebraMap F k j.1.val) c
  product : ∀ (b : Bases F s) (x : L.F), finitePoint (algebraMap F k b.val) (physical L x)=∏ u,branch (b,u) x

def residue {s n : ℕ} {L : Level k (2^s) n} (D : Atlas F s n L) (x : L.F) (j : Positions F s n) : k :=
  (D.branch j x).coeff 0

axiom construct [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L) : Nonempty (Atlas F s n L)

axiom regular {s n : ℕ} {L : Level k (2^s) n} (D : Atlas F s n L) (d : ℕ) (x : L.F)
    (hx : allowed L d x) (j : Positions F s n) : D.branch j x∈Set.range (incl k)

axiom zeros [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level k (2^s) n)
    (liftable : AllowsEvaluation L) (D : Atlas F s n L) (d : ℕ) (x : L.F) (nz : x≠0) (hx : allowed L d x) :
    (Finset.univ.filter (fun j => residue D x j=0)).card≤d*((2^s)^n)

end
end Lax641446.TowerZeroCount
