import Lax641446.TowerFormulaSize
import Lax641446Proofs.TowerMatrixSize
import Lax641446Proofs.TowerAlgorithmBounds
import Lax641446Proofs.TowerTupleList
import Lax641446Proofs.TowerPoints
import Lax641446Proofs.FormulaAddresses
import Lax641446Proofs.RowElimination
import Mathlib.Tactic

namespace Lax641446Proofs.TowerFormulaSize
open Lax641446.TowerMatrixSize Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix
open Lax641446.TowerExpressionSize Lax641446.TowerEquationList Lax641446.TowerComputedPencil
open Lax641446.GapReduction Lax641446.TowerFormulaSize Lax641446.TowerMonomialBounds
open Lax641446.TowerTupleList Lax641446.RowElimination
set_option backward.isDefEq.respectTransparency false

def Grows (r : ℕ) (f : ℕ → ℕ) := ∃ k : ℕ, ∀ n, f n ≤ 2^(k*r^n)

variable {r : ℕ} {f g : ℕ → ℕ}

theorem Grows.mono (a : Grows r f) (h : ∀ n, g n ≤ f n) : Grows r g := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k,fun n => (h n).trans (hk n)⟩

theorem Grows.mul (a : Grows r f) (b : Grows r g) : Grows r fun n => f n*g n := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  refine ⟨k+l,fun n => ?_⟩
  rw [add_mul,pow_add]
  exact Nat.mul_le_mul (hk n) (hl n)

theorem Grows.add (a : Grows r f) (b : Grows r g) (hr : 2≤r) : Grows r fun n => f n+g n := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  refine ⟨max k l+1,fun n => ?_⟩
  have hf := (hk n).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right (r^n) (le_max_left k l)))
  have hg := (hl n).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right (r^n) (le_max_right k l)))
  apply (Nat.add_le_add hf hg).trans
  rw [←mul_two,←pow_succ,Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _)

theorem constant (hr : 2≤r) (c : ℕ) : Grows r (fun _ => c) :=
  ⟨c,fun n => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (by positivity)))⟩

theorem degree (r : ℕ) : Grows r (fun n => r^n) :=
  ⟨1,fun n => by rw [one_mul]; exact Nat.lt_two_pow_self.le⟩

theorem growth (q : ℕ) (hr : 2≤r) : Grows r (cost r q) := by
  have d := degree r
  have c := constant hr
  have hH : Grows r (bound r) := by
    apply ((c (5*r+1)).mul (((d.mul d).mul d).mul d)).mono
    intro n
    simpa [bound,pow_succ] using (Lax641446.TowerAlgorithmBounds.windows r n 1 hr).2.1
  have w : Grows r (fun n => width r (bound r n)) := ((c (r+1)).mul hH).add (c 1) hr
  have dim : Grows r (dimension r) := d.mul w
  have l : Grows r (limit r) := by
    have ix : Grows r (fun n => n) := d.mono fun _ => (Nat.lt_pow_self hr).le
    have ex : Grows r (exponent r) := by
      apply ((ix.mul (c r)).mul (d.mul (c r))).mono
      intro n
      simp [exponent,pow_succ]
    have a : Grows r (allowance r) := (d.mul ex).mono fun n =>
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact d.mul (a.add ex hr)
  have Q : Grows r (fun n => q^(steps r n q)) := by
    apply ((l.add (c 1) hr).mul (c q)).mono
    intro n
    unfold steps Lax641446.TowerPowerTest.powerIndex
    rw [pow_succ]
    exact Nat.mul_le_mul_right q (Nat.pow_log_le_self _ (by omega))
  have t : Grows r (fun n => 2^(charge r q*r^n)) := ⟨charge r q,fun _ => le_rfl⟩
  have a := (c 1).add ((c 2).mul w) hr
  have b := (c 1).add (hH.mul (c (constantHeight r))) hr
  have col : Grows r (fun n => columnHeight r n q) :=
    ((c 1).add (Q.mul (a.add b hr)) hr).add (t.mul (c (constantHeight r))) hr
  have rows : Grows r (fun n => rowCount r n q) :=
    (c (1+q)).mul (d.mul ((c 1).add (dim.mul col) hr))
  exact ((((t.add Q hr).add dim hr).add col hr).add rows hr).add ((c q).mul d) hr

/--
---
conclusion: Lax641446.TowerFormulaSize.polynomial
---
The exponent of 2 for each size is bounded by a constant times
the tower degree. At the first level reaching the address width
this degree is smaller than r times that width. Apply the binary
address size estimate.
-/
theorem polynomial (r q : ℕ) (hr : 2≤r) :
    ∃ k : ℕ, ∀ F : Formula,
      cost r q (Nat.clog r (Lax641446.FormulaAddresses.width F)) ≤ (2*(3*formulaSize F+1))^k := by
  obtain ⟨k,hk⟩ := growth q hr
  refine ⟨k*r,fun F => ?_⟩
  let d := Lax641446.FormulaAddresses.width F
  obtain ⟨hd,small⟩ := Lax641446.FormulaAddresses.size F
  have short : r^(Nat.clog r d)<r*d := by
    cases hn : Nat.clog r d with
    | zero => rw [pow_zero]; exact lt_of_lt_of_le hr (Nat.le_mul_of_pos_right r hd)
    | succ h =>
      have previous : h<Nat.clog r d := by omega
      rw [pow_succ,Nat.mul_comm r d]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_of_lt_clog previous) (by omega)
  apply (hk _).trans
  apply le_trans _ (Nat.pow_le_pow_left small (k*r))
  rw [←pow_mul, Nat.mul_comm d, mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k short.le)

/--
---
conclusion: Lax641446.TowerFormulaSize.matrices
---
Use the same polynomial for the number of variables, equations,
coefficient lengths, generators and tuple positions. Elimination
preserves list length. Tuple enumeration counts each point once.
-/
theorem matrices {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
    {q : ℕ} (e : Fin q ≃ K) (s : ℕ) (positive : 0<s) (size : q=(2^s)^2) :
    ∃ k : ℕ, ∀ F : Formula,
      let d := Lax641446.FormulaAddresses.width F
      let r := 2^s
      let n := level s d
      let A := equations e (by positivity : 0<r) n (bound r n)
      let L := (2*(3*formulaSize F+1))^k
      dimension r n ≤ L ∧ A.length ≤ L ∧ columnHeight r n q ≤ L ∧
        (generators e s n).length ≤ L ∧ sizeOfList e s d ≤ L := by
  let r := 2^s
  have hr : 2≤r := Nat.one_lt_pow positive.ne' (by decide)
  have hq : r≤q := by change q=r^2 at size; nlinarith
  obtain ⟨k,hk⟩ := Lax641446.TowerFormulaSize.polynomial r q hr
  refine ⟨k,fun F => ?_⟩
  let d := Lax641446.FormulaAddresses.width F
  let n := level s d
  let A := equations e (by positivity : 0<r) n (bound r n)
  let L := (2*(3*formulaSize F+1))^k
  have sizeK : Fintype.card K=(2^s)^2 :=
    (Fintype.card_congr e.symm).trans ((Fintype.card_fin _).trans size)
  have ht : sizeOfList e s d ≤ q*r^n := by
    obtain ⟨nd,ls⟩ := Lax641446.TowerTupleList.listing e s n
    change (enumerate e s n).length ≤ _
    rw [←List.toFinset_card_of_nodup nd,ls,Lax641446.TowerPoints.count K s positive sizeK n]
    apply Nat.mul_le_mul_right
    rw [sizeK,←size]
    exact Nat.sub_le _ _
  have he : A.length ≤ rowCount r n q := Lax641446.TowerMatrixSize.count e hr hq n
  have hg : (generators e s n).length=dimension r n := by
    simp only [generators,List.length_map]
    exact (Lax641446.RowElimination.kernel A).1
  have hc : cost r q n ≤ L := hk F
  unfold cost at hc
  have nonneg : 0 ≤ (2:ℕ)^(charge r q*r^n) := Nat.zero_le _
  change dimension r n ≤ L ∧ A.length ≤ L ∧ columnHeight r n q ≤ L ∧
    (generators e s n).length ≤ L ∧ sizeOfList e s d ≤ L
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end Lax641446Proofs.TowerFormulaSize
