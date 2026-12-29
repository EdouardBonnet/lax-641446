import Lax641446.TowerCompanionPowers
import Lax641446Proofs.TowerCompanion
import Mathlib.Tactic

namespace Lax641446Proofs.TowerCompanionPowers
open Lax641446.TowerCompanion Lax641446.TowerCompanionPowers Lax641446.TowerField Lax641446.TowerInfinity
open Lax641446Proofs.TowerCompanion
open scoped Classical BigOperators
variable {E : Type} [Field E] {r n : ℕ}

private theorem fold_rep {I : Type} {a b : E} {v : Index r n → E} (A : I → Entries r n) (z : I → E)
    (all : ∀ i, represents a b v (A i) (z i)) (xs : List I) :
    represents a b v ((xs.map A).foldr product (scalar .one)) (xs.map z).prod := by
  induction xs with
  | nil => exact scalar_rep _ _ _ .one
  | cons i xs ih => exact product_rep (all i) ih

private theorem word_rep {a b : E} {v : Index r n → E} (y : Fin n → E)
    (gen : ∀ l, represents a b v ((build r n).generator l) (y l)) (u : Index r n) :
    represents a b v (word u) (∏ l, (y l)^(u l : ℕ)) := by
  let z (l : Fin n) := (y l)^(u l : ℕ)
  let A (l : Fin n) := power ((build r n).generator l) (u l : ℕ)
  have res := fold_rep A z (fun l => power_rep (gen l) (u l).val) (List.finRange n)
  simpa only [←List.ofFn_eq_map,Fin.prod_ofFn,word,A,z] using res

private theorem iterate_rep {a b x : E} {v : Index r n → E} {A : Entries r n}
    (h : represents a b v A x) (q k : ℕ) : represents a b v (iteratePower q A k) (x^(q^k)) := by
  induction k with
  | zero => simpa only [iteratePower,pow_zero,pow_one] using h
  | succ k ih => rw [iteratePower,pow_succ q,pow_mul]; exact power_rep ih q

/--
---
conclusion: Lax641446.TowerCompanionPowers.coordinates
---
Compose the multiplication matrices of the selected variables, then
apply the power map repeatedly. On the constant basis vector this is
multiplication by the specified powered monomial itself. Uniqueness
of monomial coefficients identifies every entry of the resulting column.
-/
theorem coordinates {K : Type} [Field K] (r : ℕ) (large : 1<r) (n : ℕ)
    (L : Level K r n) (q k : ℕ) (j u : Index r n) :
    let b := rhs r (RatFunc.X : RatFunc K)⁻¹
    L.basis.repr ((L.basis u)^(q^k)) j =
      Term.value b b⁻¹ (coefficient (by omega : 0<r) q k j u) := by
  let b := rhs r (RatFunc.X : RatFunc K)⁻¹
  let φ := algebraMap (RatFunc K) L.F
  let y (l : Fin n) := L.x l.castSucc
  have gen (l : Fin n) : represents (φ b) (φ b⁻¹) L.basis ((build r n).generator l) (y l) := by
    intro c
    have col := L.basis.sum_repr (y l*L.basis c)
    simp only [y,Lax641446Proofs.TowerCompanion.matrices r large n L] at col
    simpa only [Algebra.smul_def,value_map,mul_comm (L.basis _) _,φ,b,y] using col
  let pos : 0<r := by omega
  let zero : Index r n := fun _ => ⟨0,pos⟩
  have unit : L.basis zero=1 := by rw [L.monomials]; simp [zero]
  have act := word_rep y gen u
  rw [show (∏ l,(y l)^(u l:ℕ))=L.basis u from (L.monomials u).symm] at act
  have out := basis_coordinates L.basis b b⁻¹ _ _ (iterate_rep act q k) j zero
  simpa only [coefficient,unit,mul_one] using out

end Lax641446Proofs.TowerCompanionPowers
