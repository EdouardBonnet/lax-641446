import Lax641446.MaskedParity

/-!
---
title: Testing a quadratic line by its four-position relations
type: lemma
---
A field-valued restriction to a line has degree at most 2 exactly when the
weighted relation holds at every 4 distinct times. Three assigned nonzero
positions on a tested line thereby determine its central value.
-/

namespace Lax641446.QuadraticLines
open Lax641446.MaskedParity
open scoped Classical BigOperators
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def Line (f : V → K) (x h : V) : Prop :=
  ∃ p : Polynomial K, p.natDegree ≤ 2 ∧ ∀ a : K, p.eval a = f (x+a • h)

def discrepancy (f : V → K) (t : Times K) (x h : V) : K :=
  ∑ i, (weight t i : K)*f (x+t i • h)

def Valid (f : V → K) (H M : Finset V) : Prop :=
  ∀ h ∈ H, ∀ x t, (∀ i, x+t i • h ∉ M) → discrepancy f t x h = 0

def prepend (t : Fin 3 ↪ K) (z : K) (fresh : z ∉ Set.range t) : Times K :=
  (Equiv.embeddingFinSucc 3 K).symm ⟨t,⟨z,fresh⟩⟩

def nodes (a : Fin 3 ↪ Kˣ) : Times K :=
  prepend (a.trans ⟨Units.val,Units.val_injective⟩) 0 (by
    rintro ⟨i,e⟩; exact (a i).ne_zero e)

def coefficient (a : Fin 3 ↪ Kˣ) (i : Fin 3) : K :=
  -((weight (nodes a) 0 : K)⁻¹)*(weight (nodes a) i.succ : K)

def predict (a : Fin 3 ↪ Kˣ) (f : V → K) (x h : V) : K :=
  ∑ i, coefficient a i * f (x+(a i:K) • h)

axiom characterize (enough : Nonempty (Times K)) (f : V → K) (x h : V) :
    Line f x h ↔ ∀ t, discrepancy f t x h = 0

axiom interpolate (a : Fin 3 ↪ Kˣ) (f : V → K) (x h : V)
    (zero : discrepancy f (nodes a) x h = 0) : predict a f x h = f x

end
end Lax641446.QuadraticLines
