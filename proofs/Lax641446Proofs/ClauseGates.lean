import Lax641446.ClauseGates
import Mathlib.Tactic

namespace Lax641446Proofs.ClauseGates
open Lax641446.GapReduction Lax641446.ClauseGates
open scoped Classical
noncomputable section

theorem false_pattern (v : ℕ → Bool) (c : Clause) :
    c.eval v=false ↔ ∀ i : Fin 3, v (literals c i).index=pattern c i := by
  have bit (l : Literal) : l.eval v=false ↔ v l.index = !l.positive := by
    cases h : l.positive <;> cases hy : v l.index <;> simp [Literal.eval,h,hy]
  simp only [Clause.eval,Bool.or_eq_false_iff,bit,Fin.forall_fin_succ,literals,pattern,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.forall_fin_zero,and_true,and_assoc]

theorem match_bit {K : Type} [Field K] (b a : Bool) :
    matchValue (value b : K) a = value (decide (b=a)) := by cases b <;> cases a <;> simp [matchValue,value]

theorem value_of_boolean {K : Type} [Field K] {z : K} (bit : z^2-z=0) :
    value (decide (z=1)) = z := by
  have prod : z*(z-1)=0 := by linear_combination bit
  rcases mul_eq_zero.mp prod with h|h
  · simp [h,value]
  · simp [sub_eq_zero.mp h,value]

/--
---
conclusion: Lax641446.ClauseGates.sound
---
If a clause fails, use its actual address triple and forbidden bit pattern.
The public table and all three matching factors equal 1, forcing both gates
to 1 against the zero-product identity.
-/
theorem sound {K A : Type} [Field K] (F : Formula) (address : ℕ → A) (X : A → K)
    (Y Z : (Fin 3 → A) → (Fin 3 → Bool) → K) (laws : Identities F address X Y Z) :
    ∀ c∈F, c.eval (fun n => decide (X (address n)=1)) = true := by
  intro c hc; by_contra! fail
  let s := positions address c
  let a := pattern c
  have bits := (false_pattern (fun n => decide (X (address n)=1)) c).mp (Bool.eq_false_of_not_eq_true fail)
  have factors (i : Fin 3) : matchValue (X (s i)) (a i)=1 := by
    have sig : decide (X (s i)=1) = a i := bits i
    rw [← value_of_boolean (laws.1 (s i)),match_bit,sig]; simp [value]
  have yes : publicValue (K:=K) F address s a=1 :=
    if_pos ⟨c,hc,rfl,rfl⟩
  obtain ⟨y,z,contr⟩ := laws.2 s a
  rw [y,z,yes,factors,factors,factors] at contr
  simp at contr

/--
---
conclusion: Lax641446.ClauseGates.complete
---
Use the table times the first literal match for the first gate and the
product of the other two factors for the second. A nonzero product would
give an actual clause whose three answers realize its forbidden pattern.
-/
theorem complete {K A : Type} [Field K] (F : Formula) (address : ℕ → A) (assignment : A → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) :
    ∃ (Y Z : (Fin 3 → A) → (Fin 3 → Bool) → K),
      Identities F address (fun x => value (assignment x)) Y Z := by
  let M (s : Fin 3 → A) (a : Fin 3 → Bool) (i : Fin 3) := matchValue (value (assignment (s i)) : K) (a i)
  let Y (s : Fin 3 → A) (a : Fin 3 → Bool) := publicValue (K:=K) F address s a * M s a 0
  let Z (s : Fin 3 → A) (a : Fin 3 → Bool) := M s a 1 * M s a 2
  refine ⟨Y,Z,⟨fun p => ?_,fun s a => ⟨rfl,rfl,?_⟩⟩⟩
  · cases h : assignment p <;> simp [value,h]
  change (publicValue F address s a * M s a 0) * (M s a 1 * M s a 2) = 0
  by_cases active : ∃ c∈F, positions address c=s ∧ pattern c=a
  swap
  · simp [publicValue,active]
  obtain ⟨c,hc,rfl,rfl⟩ := active
  have mismatch : ∃ i, assignment (positions address c i) ≠ pattern c i := by
    by_contra! all
    have no := (false_pattern (fun n => assignment (address n)) c).mpr all
    rw [sat c hc] at no; contradiction
  obtain ⟨i,neq⟩ := mismatch
  have zero : M (positions address c) (pattern c) i=0 := by
    unfold M; rw [match_bit]; simp [neq,value]
  fin_cases i <;> simp_all

end
end Lax641446Proofs.ClauseGates
