import Lax641446.FiniteWeights
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
---
title: Symmetric sign rectangles in the tag argument
type: lemma
---
A symmetric Boolean matrix that passes most uniform rectangle tests is close to
a sign times a symmetric rank-one sign matrix. If both base-sign classes have
positive density, this conflicts with prescribing the sign on both diagonal classes.
-/

namespace Lax641446.SignedRectangles

open Lax641446.FiniteWeights
open scoped BigOperators
noncomputable section

variable {b : ℕ}

def pair (f : Fin b → Fin b → ℝ) : ℝ := 𝔼 i, 𝔼 j, f i j

def rectError (v : Fin b → Fin b → Bool) : ℝ :=
  pair fun r c => pair fun i j =>
    disagree (v i j) (Bool.xor (v i c) (Bool.xor (v r j) (v r c)))

def classMass (a : Fin b → Bool) (s : Bool) : ℝ := 𝔼 i, if a i = s then 1 else 0

def classError (a : Fin b → Bool) (v : Fin b → Fin b → Bool) (s : Bool) : ℝ :=
  pair fun i j => if a i = s ∧ a j = s then disagree (v i j) s else 0

axiom factor (hb : 0 < b) (v : Fin b → Fin b → Bool) (symm : ∀ i j, v i j = v j i)
    (R : ℝ) (hrect : rectError v ≤ R) :
    ∃ (c : Bool) (u : Fin b → Bool),
      (pair fun i j => disagree (v i j) (Bool.xor c (Bool.xor (u i) (u j)))) ≤ 3*R

axiom incompatible (hb : 0 < b) (a : Fin b → Bool) (v : Fin b → Fin b → Bool)
    (symm : ∀ i j, v i j = v j i) (D R : ℝ) (hrect : rectError v ≤ R)
    (balance : ∀ s, 1/4 ≤ classMass a s) (classes : ∀ s, classError a v s ≤ D) :
    (1:ℝ)/32 ≤ D+3*R

end
end Lax641446.SignedRectangles
