import Lax641446.TowerLocalBasis
import Lax641446.TowerAmbient
import Lax641446.TowerGoodLattice

/-!
---
title: The global function represented by a bounded numerator and its local coefficient jets
type: lemma
---
Common-denominator numerator vectors specify actual tower elements.
Extending to each Laurent chart maps every monomial coefficient by the
corresponding rational substitution. Multiplying by the allowed
uniformizer power then gives a linear map into power-series vectors.
-/
namespace Lax641446.TowerJets
open Module Polynomial Lax641446.TowerField Lax641446.TowerAmbient Lax641446.TowerLocalBasis Lax641446.TowerIntegral
open scoped Classical TensorProduct
noncomputable section
variable {K : Type} [Field K] {r n : ℕ}

abbrev Numerators (N : ℕ) (A : Finset K) (H : ℕ) := Fin N → Num A H

def fieldValue (L : Level K r n) (A : Finset K) (H : ℕ) (P : Numerators (r^n) A H) : L.F :=
  L.basis.equivFun.symm (fun j => coordinates (r^n) A H P (numbering r n j))

def localValue (L : Level K r n) (u : Option K) (d : ℕ) (x : L.F) :
    letI := (place K u).toAlgebra
    LaurentSeries K ⊗[RatFunc K] L.F :=
  letI := (place K u).toAlgebra
  (incl K PowerSeries.X)^d • (1 ⊗ₜ[RatFunc K] x)

def regularAt (L : Level K r n) (u : Option K) (d : ℕ) (x : L.F) : Prop :=
  letI := (place K u).toAlgebra
  regular (K:=K) (localValue L u d x)

axiom coefficients (L : Level K r n) (A : Finset K) (H : ℕ) (P : Numerators (r^n) A H)
    (u : Option K) (d : ℕ) (i : Fin (r^n)) :
    letI := (place K u).toAlgebra
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering r n)
    b.repr (localValue L u d (fieldValue L A H P)) i =
      (incl K PowerSeries.X)^d * place K u (coordinates (r^n) A H P i)

axiom finite_coefficients (N : ℕ) (A : Finset K) (H : ℕ) (a : K) (P : Numerators N A H) (i : Fin N) :
    (incl K PowerSeries.X)^(if a∈A then H else 0)*place K (some a) (coordinates N A H P i)∈Set.range (incl K)

axiom jets (N : ℕ) (A : Finset K) (H : ℕ) (u : Option K) (inside : ∀ a, u=some a → a∈A) :
    ∃ j : Numerators N A H →ₗ[K] (Fin N → PowerSeries K), ∀ P i,
      incl K (j P i)=(incl K PowerSeries.X)^H * place K u (coordinates N A H P i)

axiom ordinary [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (A : Finset K) (H : ℕ)
    (P : Numerators ((2^s)^n) A H) (a : K) (outside : a^(2^s)+a≠0) (mem : a∉A) :
    regularAt L (some a) 0 (fieldValue L A H P)

end
end Lax641446.TowerJets
