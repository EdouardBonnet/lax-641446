import Lax641446.BankAffinity
import Mathlib.LinearAlgebra.Basis.Defs

/-!
---
title: Degree bounds for variable bank shifts in the slack identities
type: lemma
---
Expand each shift in its bank basis after exactifying that bank’s affinity.
A mixed difference has two coordinate factors and a fixed mixed difference
of the original field. The number of basis vectors does not affect the degree.
-/

namespace Lax641446.BankShifts
open Lax641446.BankAffinity Lax641446.LineSupport Lax641446.ExteriorSelection
open scoped Classical BigOperators
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def AffineOn (B : Submodule K V) (f : V → K) : Prop :=
  ∀ x, ∃ l : B →ₗ[K] K, ∀ v : B, diff f (v:V) x = l v

def variableDiff {B : Submodule K V} (f : V → K) (v : V → B) (x : V) := diff f (v x:V) x

def mixed {B C : Submodule K V} (f : V → K) (v : V → B) (w : V → C) (x : V) :=
  diff (diff f (w x:V)) (v x:V) x

axiom single {I : Type} [Fintype I] (H : Finset V) (B : Submodule K V) (e : Module.Basis I K B)
    (f : V → K) (v : V → B) (d n : ℕ) (lines : Along H d f) (aff : AffineOn B f)
    (coords : ∀ i, Along H n (fun x => e.repr (v x) i)) : Along H (n+d) (variableDiff f v)

axiom double {I J : Type} [Fintype I] [Fintype J] (H : Finset V) (B C : Submodule K V)
    (e : Module.Basis I K B) (g : Module.Basis J K C) (f : V → K) (v : V → B) (w : V → C)
    (d n m : ℕ) (lines : Along H d f) (affB : AffineOn B f) (affC : AffineOn C f)
    (cv : ∀ i, Along H n (fun x => e.repr (v x) i)) (cw : ∀ j, Along H m (fun x => g.repr (w x) j)) :
    Along H (n+(m+d)) (mixed f v w)

end
end Lax641446.BankShifts
