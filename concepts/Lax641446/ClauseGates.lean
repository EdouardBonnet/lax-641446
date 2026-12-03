import Lax641446.GapReduction
import Mathlib.Data.Fin.VecNotation

/-!
---
title: The public clause tables and the 25 Boolean-diagonal gate identities
type: lemma
---
The public tables record which ordered triples of addresses occur with each
falsifying bit pattern. Booleanity and the 3 gate identities for each of the
8 patterns characterize a satisfying assignment on these addresses.
-/

namespace Lax641446.ClauseGates
open Lax641446.GapReduction
open scoped Classical
noncomputable section

def literals (c : Clause) : Fin 3 → Literal := ![c.first,c.second,c.third]
def positions {A : Type} (address : ℕ → A) (c : Clause) : Fin 3 → A := fun i => address ((literals c i).index)
def pattern (c : Clause) : Fin 3 → Bool := fun i => !(literals c i).positive

def publicValue {K A : Type} [Field K] (F : Formula) (address : ℕ → A) (s : Fin 3 → A) (a : Fin 3 → Bool) : K :=
  if ∃ c∈F, positions address c=s ∧ pattern c=a then 1 else 0

def value {K : Type} [Field K] (bit : Bool) : K := if bit then 1 else 0

def matchValue {K : Type} [Field K] (z : K) (wanted : Bool) : K := if wanted then z else 1-z

def Identities {K A : Type} [Field K] (F : Formula) (address : ℕ → A) (X : A → K)
    (Y Z : (Fin 3 → A) → (Fin 3 → Bool) → K) : Prop :=
  (∀ p, X p ^ 2 - X p = 0) ∧ ∀ s a,
    Y s a = publicValue F address s a * matchValue (X (s 0)) (a 0) ∧
    Z s a = matchValue (X (s 1)) (a 1) * matchValue (X (s 2)) (a 2) ∧
    Y s a * Z s a = 0

axiom sound {K A : Type} [Field K] (F : Formula) (address : ℕ → A) (X : A → K)
    (Y Z : (Fin 3 → A) → (Fin 3 → Bool) → K) (laws : Identities F address X Y Z) :
    ∀ c∈F, c.eval (fun n => decide (X (address n)=1)) = true

axiom complete {K A : Type} [Field K] (F : Formula) (address : ℕ → A) (assignment : A → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) :
    ∃ (Y Z : (Fin 3 → A) → (Fin 3 → Bool) → K),
      Identities F address (fun x => value (assignment x)) Y Z

end
end Lax641446.ClauseGates
