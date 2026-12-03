import Lax641446.QuadraticLines
import Lax641446Proofs.MaskedParity
import Mathlib.Tactic

namespace Lax641446Proofs.QuadraticLines
open Lax641446.MaskedParity Lax641446.QuadraticLines
open scoped BigOperators Classical
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem relation_of_line {f : V → K} {x h : V} (line : Line f x h) (t : Times K) :
    discrepancy f t x h = 0 := by
  obtain ⟨p,deg,values⟩ := line
  simpa only [discrepancy,← values] using MaskedParity.degree_check t p deg

/--
---
conclusion: Lax641446.QuadraticLines.characterize
---
Interpolate at 3 fixed nodes. To check any other time, prepend it as a
fourth node. The two relations have identical tails and nonzero first weight.
-/
theorem characterize (enough : Nonempty (Times K)) (f : V → K) (x h : V) :
    Line f x h ↔ ∀ t, discrepancy f t x h = 0 := by
  refine ⟨relation_of_line,?_⟩
  intro exactAt
  let t := (Fin.succEmb 3).trans enough.some
  let v (i : Fin 3) := f (x+t i • h)
  let p := Lagrange.interpolate Finset.univ (fun i => t i) v
  have deg : p.natDegree ≤ 2 := by
    by_cases zero : p=0
    · simp [zero]
    have small := Lagrange.degree_interpolate_lt (s:=Finset.univ) v t.injective.injOn
    have lt : p.natDegree < 3 := (Polynomial.natDegree_lt_iff_degree_lt zero).mpr (by simpa [p] using small)
    omega
  have nodesEq (i : Fin 3) : p.eval (t i) = f (x+t i • h) :=
    Lagrange.eval_interpolate_at_node v t.injective.injOn (Finset.mem_univ i)
  refine ⟨p,deg,?_⟩
  intro z
  by_cases used : z ∈ Set.range t
  · obtain ⟨i,rfl⟩ := used; exact nodesEq i
  let u := prepend t z used
  have first : u 0 = z := rfl
  have rest (i : Fin 3) : u i.succ = t i := rfl
  have left := MaskedParity.degree_check u p deg
  have right := exactAt u
  unfold discrepancy at right
  rw [Fin.sum_univ_succ] at left right
  simp only [first,rest,nodesEq] at left right
  exact mul_left_cancel₀ (weight u 0).ne_zero (add_right_cancel (left.trans right.symm))

/--
---
conclusion: Lax641446.QuadraticLines.interpolate
---
Solve the weighted four-position relation for the value at time zero.
-/
theorem interpolate (a : Fin 3 ↪ Kˣ) (f : V → K) (x h : V)
    (zero : discrepancy f (nodes a) x h = 0) : predict a f x h = f x := by
  let t := nodes a
  have first : t 0=0 := rfl
  have rest (i : Fin 3) : t i.succ=(a i:K) := rfl
  change (∑ i, (weight t i:K)*f (x+t i • h))=0 at zero
  rw [Fin.sum_univ_succ] at zero
  simp only [first,zero_smul,add_zero,rest] at zero
  have eq : (∑ i : Fin 3, (weight t i.succ:K)*f (x+(a i:K) • h)) = -((weight t 0:K)*f x) := by
    linear_combination zero
  unfold predict coefficient
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change -((weight t 0:K)⁻¹) * _ = _
  rw [eq]
  simp [(weight t 0).ne_zero]

theorem scale_line {f : V → K} {x h : V} (a : Kˣ) (line : Line f x h) : Line f x ((a:K) • h) := by
  obtain ⟨p,deg,values⟩ := line
  let v := Polynomial.C (a:K) * Polynomial.X
  have small : v.natDegree ≤ 1 := by simp [v,a.ne_zero]
  refine ⟨p.comp v,Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul deg small).trans (by decide)),?_⟩
  intro z
  rw [Polynomial.eval_comp]
  simp only [v,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,values,smul_smul]
  rw [mul_comm]

end
end Lax641446Proofs.QuadraticLines
