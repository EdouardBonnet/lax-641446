import Lax641446.LocalBlockWriters
import Lax641446Proofs.ColumnWriters
import Lax641446Proofs.TowerNegativeRows

namespace Lax641446Proofs.LocalBlockWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerPolynomialData
open Lax641446.TowerNegativeRows Lax641446.ArrayWriters
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.FractionArrays
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical

variable {α K : Type} {c : α → BitString} {L n h : α → ℕ} {q : ℕ}

theorem search (hn : Small c n) (p : α → ℕ → Prop)
    (hp : Test (indexed c n) (fun x => p x.1 x.2))
    (lt : ∀ x, h x<n x) (hit : ∀ x, p x (h x)) (miss : ∀ x j, j<h x → ¬p x j) :
    Small c h := by
  obtain ⟨N,hN,ne⟩ := hn
  obtain ⟨u,hu,eq⟩ := hp
  refine ⟨_,hN.find hu,fun x => ?_⟩
  rw [ne]
  apply (List.findIdx_eq (by simpa using lt x)).mpr
  constructor
  · simp only [List.getElem_range,decide_eq_true_eq]
    exact (eq ⟨x,⟨_,lt x⟩⟩).mpr (hit x)
  · intro j hj
    simp only [List.getElem_range,decide_eq_false_iff_not]
    exact mt (eq ⟨x,⟨j,hj.trans (lt x)⟩⟩).mp (miss x j hj)

variable [Field K] [DecidableEq K]

theorem first (hL : Small c L) {p : α → Dense K} (hp : Plain c L p)
    (valid : ∀ x, Dense.poly (p x)≠0) (room : ∀ x, Dense.first (p x)<L x) :
    Small c (fun x => Dense.first (p x)) := by
  obtain ⟨src,time⟩ := indices c L
  obtain ⟨v,hv,eq⟩ := hp src time (fun p => p.2.isLt)
  apply search hL (fun x i => Dense.coeff (p x) i≠0) _ room
  · intro x
    rw [Lax641446.TowerPolynomialData.first_degree _ (valid x),←Lax641446.TowerPolynomialData.coefficient]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (valid x)
  · intro x i hi
    rw [Lax641446.TowerPolynomialData.first_degree _ (valid x)] at hi
    rw [←Lax641446.TowerPolynomialData.coefficient,Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi]
    simp
  · exact ⟨_,(hv 0).not,fun x => by rw [eq]⟩

variable [Fintype K] [CharP K 2] {a : ∀ x, Fin (n x) → Fraction K}

omit [DecidableEq K] in
theorem den (e : Fin q ≃ K) (hL : Small c L) (hn : Small c n)
    (ha : Vector c L n a) : Plain c L (fun x => denominator (a x)) := by
  have eq (v : List (Fraction K)) :
      (v.foldr Fraction.mul (Fraction.natural [1])).den=product (v.map Fraction.den) := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      change Dense.mul x.den _=Dense.mul x.den _
      rw [ih]
      rfl
  have res := (fold e hL hn Fraction.mul (Fraction.natural [1]) Ratio.mul ha).2
  simpa only [eq,List.map_ofFn,Function.comp_def,denominator] using res

omit [DecidableEq K] in
theorem col (e : Fin q ≃ K) (hL : Small c L) (hn : Small c n)
    (ha : Vector c L n a) (j : ∀ x, Fin (n x)) (hj : Small c (fun x => (j x).val)) :
    Plain c L (fun x => column (a x) (j x)) := by
  let b := fun x (i : Fin (n x)) => if i=j x then Fraction.natural [1] else a x i
  have hb : Vector c L n b := by
    intro β d f src i hi
    have cond : Test d (fun x => i x=j (f x)) :=
      CompanionStages.changeTest (hi.eq (hj.pull src)) (fun _ => Fin.val_inj)
    apply chooseRatio cond
    · intro γ w g u he
      simp only [b,he,if_true]
      exact Ratio.fixed _
    · intro γ w g u he
      simp only [b,he,if_false]
      exact (ha src i hi).pull u
  have eq (x : α) (i : Fin (n x)) :
      (b x i).den=if i=j x then [1] else (a x i).den := by unfold b; split <;> rfl
  have dp := den e hL hn hb
  simp only [denominator,eq] at dp
  exact (ha (Along.refl c) j hj).1.mul dp

/--
---
conclusion: Lax641446.LocalBlockWriters.block
---
Multiply the denominators and scan the coefficients for the first
nonzero one. Subtract the local allowance for the row count. The
new numerator in a column uses all denominators except its own,
which is replaced by one. The precision covers every requested row.
-/
theorem block {α K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L n h : α → ℕ) (a : ∀ x, Fin (n x) → Fraction K)
    (hL : Polytime c unary L) (hn : Polytime c unary n) (hh : Polytime c unary h)
    (ha : Lax641446.FractionArrays.Read e c L n a)
    (valid : ∀ x i, (a x i).valid) (room : ∀ x, Dense.first (denominator (a x))<L x) :
    Polytime c unary (fun x => count (a x) (h x)) ∧
    Cells e c (fun x => count (a x) (h x)) n (fun x i j =>
      if hj : j<n x then entry (a x) i ⟨j,hj⟩ else 0) := by
  have v := vector (cap:=n) (n:=n) (a:=a) (available ha) (fun _ => le_rfl)
  have nz (x : α) : Dense.poly (denominator (a x))≠0 := by
    rw [TowerNegativeRows.den_poly]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => valid x i)
  have len := first (small hL) (den e (small hL) (small hn) v) nz room
  refine ⟨(len.sub (small hh)).machine,cells e ?_⟩
  intro β d f src i j hi hj li lj
  have v' : Vector d (fun x => L (f x)) (fun x => n (f x)) (fun x => a (f x)) :=
    fun {_ _ _} u => v (src.trans u)
  have read := col e ((small hL).pull src) ((small hn).pull src) v' (fun x => ⟨_,lj x⟩) hj
  apply replaceItem (read (Along.refl d) hi (fun x =>
    (li x).trans_le ((Nat.sub_le _ _).trans (room (f x)).le)))
  intro x
  simp [entry,lj]

end Lax641446Proofs.LocalBlockWriters
