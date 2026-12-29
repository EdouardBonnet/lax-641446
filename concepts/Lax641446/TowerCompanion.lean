import Lax641446.TowerField
import Mathlib.Algebra.BigOperators.Fin

/-!
---
title: Arithmetic expressions for the multiplication matrices of every tower generator
type: construction
---
The additive relation gives a block companion matrix at each level.
Carrying both the next right side and its reciprocal lets the
construction advance by addition, subtraction and multiplication alone.
All entries are expressions in the first right side and its reciprocal.
-/
namespace Lax641446.TowerCompanion
open Lax641446.TowerField Lax641446.TowerInfinity

inductive Term where
  | zero | one | first | reciprocal
  | add (a b : Term) | neg (a : Term) | mul (a b : Term)
  deriving Repr

namespace Term

def value {R : Type} [Ring R] (a b : R) : Term → R
  | .zero => 0
  | .one => 1
  | .first => a
  | .reciprocal => b
  | .add u v => value a b u + value a b v
  | .neg u => -value a b u
  | .mul u v => value a b u * value a b v

def size : Term → ℕ
  | .zero | .one | .first | .reciprocal => 1
  | .neg u => size u + 1
  | .add u v | .mul u v => size u + size v + 1

end Term

abbrev Index (r n : ℕ) := Fin n → Fin r
abbrev Entries (r n : ℕ) := Index r n → Index r n → Term

def same {r n : ℕ} (i j : Index r n) : Bool := finFunctionFinEquiv i == finFunctionFinEquiv j

def scalar {r n : ℕ} (c : Term) : Entries r n := fun i j => if same i j then c else .zero

def plus {r n : ℕ} (A B : Entries r n) : Entries r n := fun i j => .add (A i j) (B i j)

def product {r n : ℕ} (A B : Entries r n) : Entries r n := fun i j =>
  (List.ofFn fun k : Fin (r^n) =>
    let l := finFunctionFinEquiv.symm k
    Term.mul (A i l) (B l j)).foldr Term.add Term.zero

def power {r n : ℕ} (A : Entries r n) : ℕ → Entries r n
  | 0 => scalar .one
  | e+1 => product (power A e) A

def lift {r n : ℕ} (A : Entries r n) : Entries r (n+1) := fun i j =>
  if i 0=j 0 then A (Fin.tail i) (Fin.tail j) else .zero

def companion {r n : ℕ} (B : Entries r n) : Entries r (n+1) := fun i j =>
  if (j 0).val+1<r then
    if (i 0).val=(j 0).val+1 ∧ same (Fin.tail i) (Fin.tail j) then .one else .zero
  else
    .add (if (i 0).val=0 then B (Fin.tail i) (Fin.tail j) else .zero)
      (.neg (if (i 0).val=1 ∧ same (Fin.tail i) (Fin.tail j) then .one else .zero))

structure Stage (r n : ℕ) where
  generator : Fin n → Entries r n
  next : Entries r n
  nextInv : Entries r n

def extend {r n : ℕ} (P : Stage r n) : Stage r (n+1) :=
  let Y := companion P.next
  let C := lift P.nextInv
  let Yinv := product (plus (power Y (r-1)) (scalar .one)) C
  { generator := Fin.cons Y (fun j => lift (P.generator j))
    next := product (power Y (r+1)) C
    nextInv := plus (power Yinv r) Yinv }

def build (r : ℕ) : (n : ℕ) → Stage r n
  | 0 => ⟨Fin.elim0,scalar .first,scalar .reciprocal⟩
  | n+1 => extend (build r n)

axiom matrices {K : Type} [Field K] (r : ℕ) (large : 1<r) (n : ℕ) (L : Level K r n) :
    let b := rhs r (RatFunc.X : RatFunc K)⁻¹
    ∀ (l : Fin n) (i j : Index r n), L.basis.repr (L.x l.castSucc * L.basis j) i =
      Term.value b b⁻¹ ((build r n).generator l i j)

end Lax641446.TowerCompanion
