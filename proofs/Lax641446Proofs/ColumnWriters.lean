import Lax641446.ColumnWriters
import Lax641446Proofs.CompanionStages
import Lax641446Proofs.TowerValueWriters

namespace Lax641446Proofs.ColumnWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerCompanion
open Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix Lax641446.TowerPolynomialData
open Lax641446.TowerCompanionPowers Lax641446.TowerPowerColumns Lax641446.CompanionStages
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.FractionArrays
open Lax641446Proofs.CompanionMatrices Lax641446Proofs.CompanionStages

variable {α K : Type} {c : α → BitString} {L n k : α → ℕ} {q r : ℕ}

theorem digit {j : ∀ x, Index r (n x)} (hj : Named c j) (i : ∀ x, Fin (n x))
    (hi : Small c (fun x => (i x).val)) : Small c (fun x => (j x (i x)).val) := by
  obtain ⟨u,hu,eq⟩ := hj
  obtain ⟨v,hv,he⟩ := hi
  refine ⟨_,TowerValueWriters.digit hu hv r,fun x => ?_⟩
  rw [eq,he]
  exact congrArg (fun a : Index r (n x) => (a (i x)).val)
    (finFunctionFinEquiv.symm_apply_apply (j x))

variable [Field K] [Fintype K] [CharP K 2] {b : α → Fraction K}

theorem monomial (e : Fin q ≃ K) (hr : 2≤r) (hL : Small c L) (hn : Small c n)
    (hN : Small c (fun x => r^(n x))) (hb : Ratio c L b)
    {j : ∀ x, Index r (n x)} (hj : Named c j) :
    Square (n:=n) c L b (fun x => word (j x)) := by
  have gen := generate e r hr hL hn hN hb
  simp only [Lax641446.CompanionStages.matrices,cons] at gen
  let factor := fun x (i : Fin (n x)) => power ((build r (n x)).generator i) (j x i).val
  have res : Square (n:=n) c L b
      (fun x => suffix product (scalar .one) (factor x) (n x)) := by
    apply loop e hL hN hn (fun x => suffix product (scalar .one) (factor x))
    · simp only [initial]
      exact diagonal (t:=.one) (Ratio.fixed (Fraction.natural [1]))
    intro β d f t src ht lt prev
    let i : ∀ x, Fin (n (f x)) := fun x => ⟨n (f x)-(t x+1),by have := lt x; omega⟩
    have hi : Small d (fun x => (i x).val) := (hn.pull src).sub (ht.add (Small.const 1))
    have a := gen.2.2 src i hi
    have v := digit (n:=fun x => n (f x)) (hj.pull src) i hi
    simp only [fun x => advance product (scalar .one) (factor (f x)) (t x) (lt x)]
    exact Square.prod e (hL.pull src) (hN.pull src)
      (Square.pow e (hL.pull src) (hN.pull src) a v) prev
  simpa [suffix,word,factor] using res

theorem powered (e : Fin q ≃ K) (hr : 2≤r) (hL : Small c L) (hn : Small c n)
    (hN : Small c (fun x => r^(n x))) (hk : Small c k) (hb : Ratio c L b)
    {j u : ∀ x, Index r (n x)} (hj : Named c j) (hu : Named c u) :
    Ratio c L (fun x => Fraction.run (b x) (b x).inv
      (coefficient (by omega : 0<r) q (k x) (j x) (u x))) := by
  have sq := monomial e hr hL hn hN hb hu
  have all := loop e hL hN hk (fun x => iteratePower q (word (u x))) sq
    (fun src _ _ prev => Square.pow e (hL.pull src) (hN.pull src) prev (Small.const q))
  have unit : Named (n:=n) c (fun _ _ => (⟨0,by omega⟩ : Fin r)) := by
    simp [Named]
    exact Small.const _
  exact all (Along.refl c) hj unit

theorem allColumns (e : Fin q ≃ K) (hr : 2≤r) (u : Option K) (hL : Small c L)
    (hn : Small c n) (hN : Small c (fun x => r^(n x))) (hH : Small c (fun x => bound r (n x)))
    (hl : Small c (fun x => steps r (n x) q)) (hQ : Small c (fun x => q^(steps r (n x) q)))
    {j : ∀ x, Index r (n x)} (hj : Named c j) :
    Vector c L (fun x => dimension r (n x))
      (fun x => columns (by omega : 0<r) q (bound r (n x)) (width r (bound r (n x))) u (j x)) := by
  intro β d f src i hi
  let a := fun x => Lax641446.TowerPackedColumns.decode r (n (f x)) (width r (bound r (n (f x)))) (i x)
  have hw := (((Small.const (r+1)).mul hH).add (Small.const 1)).pull src
  have exponent : Small d (fun x => (a x).2.val) := hi.mod hw
  have mon : Named (n:=fun x => n (f x)) d (fun x => (a x).1) :=
    named (n:=fun x => n (f x)) (i:=fun x => (finProdFinEquiv.symm (i x)).1) (hi.div hw)
  let X := variableAt u
  have top := Ratio.pow e (hL.pull src) (Ratio.fixed X) exponent
  have bot := Ratio.pow e (hL.pull src) (Ratio.fixed ((X.pow r).add X.neg)) (hH.pull src)
  have sc := Ratio.pow e (hL.pull src) (top.mul bot.inv) (hQ.pull src)
  exact sc.mul (powered e hr (hL.pull src) (hn.pull src) (hN.pull src) (hl.pull src)
    (Ratio.fixed (start r X)) (hj.pull src) mon)

/--
---
conclusion: Lax641446.ColumnWriters.columns_fp
---
Read the digits of the packed monomial and multiply the corresponding
powers in the specified order. Iterate the field-cardinality power
and select the entry at the unit monomial. The fixed local variable
and its scale use the same bounded fraction arithmetic.
-/
theorem columns_fp {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (r : ℕ) (hr : 2≤r) (L n : α → ℕ) (u : Option K)
    (j : ∀ x, Index r (n x)) (hL : Polytime c unary L) (hn : Polytime c unary n)
    (hN : Polytime c unary (fun x => r^(n x))) (hH : Polytime c unary (fun x => bound r (n x)))
    (hl : Polytime c unary (fun x => steps r (n x) q))
    (hQ : Polytime c unary (fun x => q^(steps r (n x) q)))
    (hj : Polytime c unary (fun x => (finFunctionFinEquiv (j x)).val)) :
    Lax641446.FractionArrays.Read e c L (fun x => dimension r (n x))
      (fun x => columns (by omega : 0<r) q (bound r (n x)) (width r (bound r (n x))) u (j x)) := by
  have N := small hN
  have H := small hH
  have dim := N.mul (((Small.const (r+1)).mul H).add (Small.const 1))
  exact (allColumns e hr u (small hL) (small hn) N H (small hl) (small hQ) (j:=j)
    (small hj)).store e _ dim

end Lax641446Proofs.ColumnWriters
