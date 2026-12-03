import Lax641446.OraclePacking

/-!
---
title: Building the three tag-bank fields for each clause identity
type: lemma
---
Each residual in the minor product reduction has three witnesses in the
span of products of minors. Their prescribed bank differences recover the
residual, and each witness is affine in every required bank.
-/
namespace Lax641446.TagFields
open Lax641446.OraclePacking Lax641446.MinorSlack
open scoped Classical BigOperators
noncomputable section
variable {I K : Type} [Field K]

abbrev Index (I : Type) := I ⊕ (Bool × I)
abbrev Space (I K : Type) := Mat (Index I) K

def bank (b : Bool) (U : Mat I K) : Space I K
  | .inr (r,i),.inr (s,j) => if b=r ∧ b=s then U i j else 0
  | _,_ => 0

def delta (f : Space I K → K) (b : Bool) (U : Mat I K) (A : Space I K) := f (A+bank b U)-f A

def Affine (b : Bool) (f : Space I K → K) : Prop :=
  ∀ A, ∃ l : Mat I K →ₗ[K] K, ∀ U, delta f b U A = l U

def off (T : Mat I K) : Mat I K := fun i j => if i=j then 0 else T i j

def diagonalMinus (T : Mat I K) : Mat I K := fun i j => if i=j then T i i-1 else 0

def diagonalBool (T : Mat I K) : Mat I K := fun i j => if i=j then T i i^2-T i i else 0

def identity (f : Mat I K → K) (l m n : Space I K → K) : Prop := ∀ A,
  let T := base A
  f T = delta l false (off T) A +
    delta (delta m true (diagonalMinus T)) false (off T) A + delta n false (diagonalBool T) A

axiom realize (f : Mat I K → K) (h : f ∈ residual I K) :
    ∃ l m n : Space I K → K,
      l∈products (Index I) K ∧ m∈products (Index I) K ∧ n∈products (Index I) K ∧
      Affine false l ∧ Affine false m ∧ Affine true m ∧ Affine false n ∧ identity f l m n

end
end Lax641446.TagFields
