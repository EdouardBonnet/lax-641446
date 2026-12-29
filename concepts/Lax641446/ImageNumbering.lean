import Lax641446.TableWriters

/-!
---
title: Numbering the image of a polynomially bounded enumeration
type: construction
---
Keep exactly the first occurrence of each value. To rank a target,
count the retained indices strictly before its first occurrence.
A bounded equality test suffices for both operations.
-/
namespace Lax641446.ImageNumbering
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TableWriters
noncomputable section
open scoped Classical

def fresh (same : ℕ → ℕ → Prop) (i : ℕ) := ∀ j < i, ¬same j i
def reps (n : ℕ) (same : ℕ → ℕ → Prop) := (Finset.range n).filter (fresh same)
def rank (n : ℕ) (same : ℕ → ℕ → Prop) (hit : ℕ → Prop) :=
  ((reps n same).filter fun i => ∀ j < i+1, ¬hit j).card

axiom number {X : Type} {n : ℕ} (f : Fin n → X) (onto : Function.Surjective f)
    (same : ℕ → ℕ → Prop) (good : ∀ i j : Fin n, same i.val j.val ↔ f i=f j) :
    ∃ e : X ≃ Fin (reps n same).card, ∀ (x : X) (hit : ℕ → Prop),
      (∀ i : Fin n, hit i.val ↔ f i=x) → (e x).val=rank n same hit

axiom machines (n : BitString → ℕ) (same : BitString → ℕ → ℕ → Prop) (hit : BitString → ℕ → Prop)
    (hn : Polytime id unary n)
    (hs : Polytime indexCode encodeBool (fun p => decide (same p.1.1 p.1.2 p.2)))
    (ht : Polytime oneIndex encodeBool (fun p => decide (hit p.1 p.2))) :
    Polytime id unary (fun z => (reps (n z) (same z)).card) ∧
    Polytime id unary (fun z => rank (n z) (same z) (hit z))

end
end Lax641446.ImageNumbering
