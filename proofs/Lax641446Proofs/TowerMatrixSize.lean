import Lax641446.TowerMatrixSize
import Lax641446Proofs.TowerExpressionSize
import Lax641446Proofs.TowerNegativeRows
import Mathlib.Tactic

namespace Lax641446Proofs.TowerMatrixSize
open Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix Lax641446.TowerEquationList
open Lax641446.TowerCompanion Lax641446.TowerExpressionSize Lax641446.TowerMatrixSize
open Lax641446.TowerPowerColumns Lax641446.TowerPolynomialData Lax641446.TowerPackedColumns
open Lax641446Proofs.TowerPolynomialData
variable {F : Type} [Field F] {q r : ℕ}
set_option backward.isDefEq.respectTransparency false

theorem densePower (x : Dense F) (k : ℕ) : (Dense.pow x k).length ≤ 1+k*x.length := by
  induction k with
  | zero => simp [Dense.pow]
  | succ k ih =>
    apply (length_mul _ _).trans
    rw [Nat.succ_mul]
    omega

theorem fracPower (x : Fraction F) (k : ℕ) : (x.pow k).height ≤ 1+k*x.height := by
  apply max_le
  · exact (densePower x.num k).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (le_max_left _ _)) _)
  · exact (densePower x.den k).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (le_max_right _ _)) _)

omit [Field F] in
theorem inverse (x : Fraction F) : x.inv.height=x.height := max_comm _ _

theorem start_bound (x : Fraction F) (hx : x.height ≤ 2) (r : ℕ) :
    (start r x).height ≤ constantHeight r := by
  unfold start constantHeight
  rw [inverse]
  apply (height_add _ _).trans
  have h := fracPower x.inv r
  rw [inverse] at h ⊢
  nlinarith

theorem factor_bound (x : Fraction F) (hx : x.height ≤ 2) (r H e : ℕ)
    (he : e ≤ width r H) :
    (factor r H e x).height ≤ 1+2*width r H+(1+H*constantHeight r) := by
  unfold factor
  apply (height_mul _ _).trans
  rw [inverse]
  apply Nat.add_le_add
  · have := fracPower x e
    nlinarith
  · apply (fracPower _ _).trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply (height_add _ _).trans
    have neg : x.neg.height = x.height := by simp [Fraction.neg,Fraction.height,Dense.neg]
    unfold constantHeight
    have := fracPower x r
    nlinarith

/--
---
conclusion: Lax641446.TowerMatrixSize.height
---
Both local variable substitutions have height at most 2. Bound the
power of the scaling factor directly and charge every node of the
fully expanded companion expression its input height.
-/
theorem height (hr : 2≤r) (hq : r≤q) (n : ℕ) (u : Option F) (j : Index r n)
    (a : Fin (dimension r n)) :
    (columns (by omega : 0<r) q (bound r n) (width r (bound r n)) u j a).height ≤
      columnHeight r n q := by
  let x := variableAt u
  let H := bound r n
  let W := width r H
  let z := decode r n W a
  let Q := q^(steps r n q)
  have hx : x.height≤2 := by cases u <;> simp [x,variableAt,Fraction.height]
  have h₁ := factor_bound x hx r H z.2.val z.2.isLt.le
  have h₂ := start_bound x hx r
  unfold columns column columnHeight
  apply (height_mul _ _).trans
  apply Nat.add_le_add
  · exact (fracPower _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₁) _)
  · apply (Lax641446.TowerPolynomialData.height _ _ _).trans
    apply Nat.mul_le_mul (Lax641446.TowerExpressionSize.expanded r n q hr hq _ _)
    rw [inverse,max_self]
    exact max_le (by unfold constantHeight; omega) h₂

theorem flattenBound {α β : Type} (A : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a, (f a).length ≤ m) : (A.flatMap f).length ≤ A.length*m := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h a)

/--
---
conclusion: Lax641446.TowerMatrixSize.count
---
Each block has at most one more row than the sum of its denominator
lengths. Multiply by the number of monomials and the upper bound of
one plus the field size for the places.
-/
theorem count [DecidableEq F] (e : Fin q ≃ F) (hr : 2≤r) (hq : r≤q) (n : ℕ) :
    (equations e (by omega : 0<r) n (bound r n)).length ≤ rowCount r n q := by
  let m := 1+dimension r n*columnHeight r n q
  have lp : (places e r).length ≤ 1+q := by
    unfold places
    rw [List.length_cons,List.length_map,add_comm]
    apply Nat.add_le_add_left
    exact List.length_filter_le _ _ |>.trans_eq List.length_ofFn
  unfold equations rowCount
  apply (flattenBound _ _ (r^n*m) ?_).trans (Nat.mul_le_mul_right _ lp)
  intro u
  apply (flattenBound _ _ m ?_).trans
  · simp
  intro k
  simp only [rows,List.length_ofFn]
  apply Lax641446.TowerNegativeRows.row_bound _ _ (columnHeight r n q)
  intro a
  exact (le_max_right _ _).trans (Lax641446.TowerMatrixSize.height hr hq n u (finFunctionFinEquiv.symm k) a)

end Lax641446Proofs.TowerMatrixSize
