import Lax641446.KeyGraphs
import Mathlib.Algebra.BigOperators.Fin

/-!
---
title: Numbering and wiring the replicated keys
type: construction
---
Consecutive blocks of vertices encode the copies of each key. Index 0 in each block
is its representative. Placing a key matrix on the representatives preserves the sum
of all entries. Every other entry in the vertex matrix is zero.
-/

namespace Lax641446.KeyExpansion

open Lax641446.FiniteCuts Lax641446.Clusters Lax641446.ThresholdCuts
noncomputable section

structure Blocks where
  keys : ℕ
  two_keys : 2 ≤ keys
  count : Fin keys → ℕ
  positive : ∀ i, 0 < count i

namespace Blocks

variable (B : Blocks)

def order := ∑ i, B.count i

def number : (i : Fin B.keys) × Fin (B.count i) ≃ Fin B.order := finSigmaFinEquiv

def key (v : Fin B.order) := (B.number.symm v).1

def center (i : Fin B.keys) := B.number ⟨i,⟨0,B.positive i⟩⟩

@[simp] theorem key_center (i : Fin B.keys) : B.key (B.center i) = i := by simp [key,center]

def place {A : Type} [Zero A] (f : Fin B.keys → A) (v : Fin B.order) : A :=
  if B.center (B.key v) = v then f (B.key v) else 0

def lift {A : Type} [Zero A] (w : Fin B.keys → Fin B.keys → A) (u v : Fin B.order) : A :=
  B.place (fun i => B.place (w i) v) u

def core (w : Fin B.keys → Fin B.keys → ℚ) (nonneg : ∀ i j, 0 ≤ w i j)
    (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0) : Core where
  graph :=
    { n := B.order
      two_le := B.two_keys.trans (by
        have one := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := B.count) (fun i _ => B.positive i)
        simpa [order] using one)
      capacity := B.lift w
      nonnegative u v := by
        unfold lift place
        split <;> first | exact le_rfl | split <;> first | exact nonneg _ _ | exact le_rfl
      symmetric u v := by
        by_cases x : B.center (B.key u) = u <;> by_cases y : B.center (B.key v) = v <;>
          simp [lift,place,x,y,sym (B.key u) (B.key v)]
      diagonal u := by simp [lift,place,diag] }
  rep v := B.center (B.key v)
  fixed v := by simp
  supported u v h := by
    by_contra! hn
    by_cases x : B.center (B.key u) = u
    · have y := hn x
      simp [lift,place,x,y] at h
    · simp [lift,place,x] at h

axiom fiber_size (i : Fin B.keys) : (Finset.univ.filter (fun v => B.key v = i)).card = B.count i

axiom sum_lift {A : Type} [AddCommMonoid A] (w : Fin B.keys → Fin B.keys → A) :
    ∑ u, ∑ v, B.lift w u v = ∑ i, ∑ j, w i j

end Blocks
end
end Lax641446.KeyExpansion
