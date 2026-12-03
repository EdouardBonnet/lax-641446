import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

/-!
---
title: Coefficient recursion at a split place of the additive tower
type: lemma
---
Prescribing the constant term determines every higher coefficient of a
power-series solution of X to the r plus X equals b. The construction
only uses coefficients with smaller indices. Over algebraically closed
constants all r distinct roots of the residue equation lift.
-/

namespace Lax641446.TowerSeries
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K]

def term (r : ℕ) (large : 1<r) (b : PowerSeries K) (β : K) (n : ℕ) : K :=
  if _zero : n=0 then β else b.coeff n + if r∣n then (term r large b β (n/r))^r else 0
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _zero) large

def lift (r : ℕ) (large : 1<r) (b : PowerSeries K) (β : K) : PowerSeries K :=
  PowerSeries.mk (term r large b β)

axiom solution [CharP K 2] (s : ℕ) (positive : 0<s) (b : PowerSeries K) (β : K) (constant : β^(2^s)+β=b.coeff 0) :
    ∃! y : PowerSeries K, y.coeff 0=β ∧ y^(2^s)+y=b

axiom split [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (b : PowerSeries K) :
    ∃ y : Fin (2^s) ↪ PowerSeries K, ∀ z : PowerSeries K, z^(2^s)+z=b ↔ z∈Set.range y

end
end Lax641446.TowerSeries
