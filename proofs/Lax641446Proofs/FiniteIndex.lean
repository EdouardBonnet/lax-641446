import Lax641446.FiniteIndex
import Lax641446Proofs.SpanIndex

namespace Lax641446Proofs.FiniteIndex
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FiniteIndex
open Lax641446Proofs.ArrayWriters
open scoped Classical
variable {α I : Type} {c : α → BitString} {n : α → ℕ} {X Y : Formula → Type}

theorem change {m : α → ℕ} (h : Small c n) (eq : ∀ x, n x=m x) : Small c m :=
  funext eq ▸ h

theorem pow (h : Small c n) (k : ℕ) : Small c (fun x => (n x)^k) := by
  induction k with
  | zero => simpa using (Small.const (c:=c) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem sum (s : Finset I) {v : α → I → ℕ} (hv : ∀ i, Small c (fun x => v x i)) :
    Small c (fun x => ∑ i ∈ s, v x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Small.const (c:=c) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hv i).add ih

theorem parts {m : α → ℕ} (hm : Small c m) (v : ∀ x, Fin (n x) × Fin (m x)) :
    Small c (fun x => (finProdFinEquiv (v x)).val) ↔
    Small c (fun x => (v x).1.val) ∧ Small c (fun x => (v x).2.val) := by
  constructor
  · intro h
    constructor
    · apply change (h.div hm)
      intro x
      exact congrArg (fun z => z.1.val) (finProdFinEquiv.symm_apply_apply (v x))
    · apply change (h.mod hm)
      intro x
      exact congrArg (fun z => z.2.val) (finProdFinEquiv.symm_apply_apply (v x))
  · rintro ⟨left,right⟩
    exact right.add (hm.mul left)

theorem digits (k : ℕ) (h : Small c n) (v : ∀ x, Fin k → Fin (n x)) :
    Small c (fun x => (finFunctionFinEquiv (v x)).val) ↔
    ∀ i, Small c (fun x => (v x i).val) := by
  constructor
  · intro code i
    apply change ((code.div (pow h i.val)).mod h)
    intro x
    exact congrArg (fun z => (z i).val) (finFunctionFinEquiv.symm_apply_apply (v x))
  · intro all
    exact sum Finset.univ (v:=fun x i => (v x i).val*n x^i.val) (fun i => (all i).mul (pow h i.val))

/--
---
conclusion: Lax641446.FiniteIndex.two
---
Multiplication computes the product size. Division by the size of
the second space and the corresponding remainder recover the
coordinates. The inverse operation uses multiplication and addition.
-/
theorem two (A : Code X) (B : Code Y) :
    ∃ h, ∀ {α : Type} (c : α → BitString) (F : α → Formula), Polytime c encodeFormula F →
      ∀ u : ∀ x, X (F x) × Y (F x), Reads (pair A B h) c F u ↔
        Reads A c F (fun x => (u x).1) ∧ Reads B c F (fun x => (u x).2) := by
  refine ⟨((small A.time).mul (small B.time)).machine,?_⟩
  intro α c F src u
  have iff := parts (n:=fun x => A.count (F x)) ((small B.time).pull (SpanIndex.along src))
    (fun x => (A.num (F x) (u x).1,B.num (F x) (u x).2))
  constructor
  · intro h
    obtain ⟨l,r⟩ := iff.mp (small h)
    exact ⟨l.machine,r.machine⟩
  · rintro ⟨l,r⟩
    exact (iff.mpr ⟨small l,small r⟩).machine

/--
---
conclusion: Lax641446.FiniteIndex.many
---
An ordering of the fixed index set identifies each function
with a bounded tuple. Each digit is recoverable by division and
remainder. Summing against the corresponding fixed powers of the
base reconstructs the unique number of the function.
-/
theorem many (I : Type) [Fintype I] (A : Code X) :
    ∃ h, ∀ {α : Type} (c : α → BitString) (F : α → Formula), Polytime c encodeFormula F →
      ∀ u : ∀ x, I → X (F x), Reads (tuple (I:=I) A h) c F u ↔
        ∀ i, Reads A c F (fun x => u x i) := by
  refine ⟨(pow (small A.time) _).machine,?_⟩
  intro α c F src u
  let ix := Fintype.equivFin I
  have iff := digits (Fintype.card I) ((small A.time).pull (SpanIndex.along src))
    (fun x i => A.num (F x) (u x (ix.symm i)))
  constructor
  · intro h i
    have out := iff.mp (small h) (ix i)
    simp only [Equiv.symm_apply_apply] at out
    exact out.machine
  · intro h
    exact (iff.mpr (fun i => small (h (ix.symm i)))).machine

end Lax641446Proofs.FiniteIndex
