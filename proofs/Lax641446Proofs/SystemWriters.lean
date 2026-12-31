import Lax641446.SystemWriters
import Lax641446Proofs.LocalBlockWriters
import Lax641446Proofs.TowerPencilWriters

namespace Lax641446Proofs.SystemWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerPencilWriters
open Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix Lax641446.TowerPolynomialData
open Lax641446.TowerNegativeRows Lax641446.RowElimination
open Lax641446.TowerMatrixSize hiding count
set_option backward.isDefEq.respectTransparency false
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.FractionArrays
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical

variable {α β K : Type} {c : α → BitString} {n m k : α → ℕ} {q r : ℕ}

def offset {X : Type} {d : ℕ} (a : Fin d → List X) (t : ℕ) :=
  (((List.finRange d).take t).flatMap a).length

theorem total {X : Type} {d : ℕ} (a : Fin d → List X) :
    offset a d=((List.finRange d).flatMap a).length := by
  simp [offset,List.take_of_length_le]

theorem more {X : Type} {d t : ℕ} (a : Fin d → List X) (h : t<d) :
    offset a (t+1) = offset a t + (a ⟨t,h⟩).length := by
  have ht : t<(List.finRange d).length := by simpa
  rw [offset,offset,List.take_succ_eq_append_getElem ht,List.flatMap_append,
    List.length_append,List.flatMap_singleton,List.getElem_finRange]
  rfl

theorem locate {X : Type} {d i : ℕ} (a : Fin d → List X)
    (hi : i<((List.finRange d).flatMap a).length) :
    ∃ t : Fin d, i<offset a (t.val+1) ∧ (∀ j<t.val, ¬ i<offset a (j+1)) ∧
      ∃ h : i-offset a t < (a t).length,
        ((List.finRange d).flatMap a)[i]=(a t)[i-offset a t] := by
  have hd : 0<d := by
    by_contra! he
    obtain rfl := Nat.eq_zero_of_le_zero he
    simp at hi
  have ex : ∃ j, j<d ∧ i<offset a (j+1) :=
    ⟨d-1,by omega,by rw [Nat.sub_add_cancel hd,total]; exact hi⟩
  let t := Nat.find ex
  have h : t<d ∧ i<offset a (t+1) := Nat.find_spec ex
  have before (j : ℕ) (hj : j<t) : ¬i<offset a (j+1) :=
    fun le => Nat.find_min ex hj ⟨hj.trans h.1,le⟩
  have lo : offset a t ≤ i := by
    by_cases ht : t=0
    · simp [ht,offset]
    · have l := before (t-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at l
      omega
  have lt : i-offset a t < (a ⟨t,h.1⟩).length := by
    have l := h.2
    rw [more a h.1] at l
    omega
  refine ⟨⟨t,h.1⟩,h.2,before,lt,?_⟩
  have ht : t<(List.finRange d).length := by simpa using h.1
  have eq : (List.finRange d).flatMap a = ((List.finRange d).take t).flatMap a ++
      (a ⟨t,h.1⟩ ++ ((List.finRange d).drop (t+1)).flatMap a) := by
    conv => lhs; rw [←List.take_append_drop t (List.finRange d)]
    rw [List.flatMap_append,List.drop_eq_getElem_cons ht,List.flatMap_cons,List.getElem_finRange]
    rfl
  apply Option.some.inj
  unfold offset at lt
  rw [←List.getElem?_eq_getElem hi,eq,List.getElem?_append_right lo,List.getElem?_append_left lt,
    List.getElem?_eq_getElem lt]
  rfl

def Rows (c : α → BitString) (m : α → ℕ) (a : ∀ x, List (Row K (m x))) :=
  Small c (fun x => (a x).length) ∧
    ∀ ⦃β : Type⦄ ⦃d : β → BitString⦄ ⦃f : β → α⦄, Along d c f →
      ∀ ⦃i j : β → ℕ⦄, Small d i → Small d j →
        ∀ (li : ∀ x, i x < (a (f x)).length) (lj : ∀ x, j x < m (f x)),
          Item d (fun x => ((a (f x))[i x]'(li x)) ⟨j x,lj x⟩)

theorem append {a b : ∀ x, List (Row K (m x))} (ha : Rows c m a) (hb : Rows c m b) :
    Rows c m (fun x => a x ++ b x) := by
  refine ⟨by simpa only [List.length_append] using ha.1.add hb.1,?_⟩
  intro β d f src i j hi hj li lj
  apply chooseItem (hi.lt (ha.1.pull src))
  · intro γ w g u yes
    apply replaceItem (ha.2 (src.trans u) (hi.pull u) (hj.pull u) yes (fun x => lj _))
    intro x
    dsimp only
    rw [List.getElem_append_left (yes x)]
  · intro γ w g u no
    have le (x : γ) : (a (f (g x))).length ≤ i (g x) := le_of_not_gt (no x)
    have lt (x : γ) : i (g x) - (a (f (g x))).length < (b (f (g x))).length := by
      have l := li (g x)
      rw [List.length_append] at l
      have := le x
      omega
    apply replaceItem (hb.2 (src.trans u) ((hi.sub (ha.1.pull src)).pull u) (hj.pull u) lt (fun x => lj _))
    intro x
    dsimp only
    rw [List.getElem_append_right (le x)]

variable {a : ∀ x, Fin (n x) → List (Row K (m x))}
def Blocks (c : α → BitString) (n m : α → ℕ) (a : ∀ x, Fin (n x) → List (Row K (m x))) :=
  ∀ ⦃β : Type⦄ ⦃d : β → BitString⦄ ⦃f : β → α⦄, Along d c f →
    ∀ (i : ∀ x, Fin (n (f x))), Small d (fun x => (i x).val) →
      Rows d (fun x => m (f x)) (fun x => a (f x) (i x))

theorem prefixLength (ha : Blocks c n m a) (hk : Small c k) (le : ∀ x, k x≤n x) :
    Small c (fun x => offset (a x) (k x)) := by
  obtain ⟨src,time⟩ := indices c n
  obtain ⟨v,hv,ve⟩ := (ha src (fun p => p.2) time).1
  obtain ⟨u,hu,ue⟩ := hk
  refine ⟨_,hu.sum hv,fun x => ?_⟩
  rw [ue]
  suffices ∀ l, l≤n x →
      ∑ i ∈ Finset.range l, v (pair (c x) (List.replicate i true)) = offset (a x) l from this _ (le x)
  intro l h
  induction l with
  | zero => simp [offset]
  | succ l ih =>
    rw [Finset.sum_range_succ,ih (by omega),more (a x) h]
    exact congrArg (_ + ·) (ve ⟨x,⟨l,h⟩⟩)

theorem Blocks.pull (ha : Blocks c n m a) {d : β → BitString} {f : β → α} (src : Along d c f) :
    Blocks d (fun x => n (f x)) (fun x => m (f x)) (fun x => a (f x)) :=
  fun {_ _ _} sub => ha (src.trans sub)

theorem flatten (hn : Small c n) (ha : Blocks c n m a) :
    Rows c m (fun x => (List.finRange (n x)).flatMap (a x)) := by
  have len := prefixLength ha hn (fun _ => le_rfl)
  simp only [total] at len
  refine ⟨len,?_⟩
  intro β d f src i j hi hj li lj
  choose t hit miss lt eq using fun x => locate (a (f x)) (li x)
  have time : Small d (fun x => (t x).val) := by
    have len' := hn.pull src
    obtain ⟨u,time⟩ := indices d (fun x => n (f x))
    have bound := prefixLength (ha.pull (src.trans u)) (time.add (Small.const 1)) (fun p => p.2.isLt)
    exact LocalBlockWriters.search len' (fun x k => i x<offset (a (f x)) (k+1))
      ((hi.pull u).lt bound) (fun x => (t x).isLt) hit miss
  have start := prefixLength (ha.pull src) time (fun x => (t x).isLt.le)
  apply replaceItem ((ha src t time).2 (Along.refl d) (hi.sub start) hj lt lj)
  intro x
  exact congrFun (eq x).symm _

open Lax641446.TowerCompanion Lax641446.TowerPackedColumns Lax641446.TowerComputedPencil
open Lax641446.TowerParameterWriters Lax641446.TowerMonomialBounds

variable [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] [CharP K 2] in
theorem assemble (e : Fin q ≃ K) {a : ∀ x, List (Row K (m x))} (h : Rows c m a) :
    ∃ (k : BitString → ℕ) (A : Lax641446.SpanWriters.Table K), Polytime id unary k ∧
      Lax641446.SpanWriters.Reads e A ∧ ∀ x,
      Lax641446.EliminationWriters.rows (k (c x)) (m x) (A (c x))=a x := by
  let B := fun x i j =>
    if hi : i < (a x).length then
      if hj : j < m x then ((a x)[i]'hi) ⟨j,hj⟩ else 0
    else 0
  have readable : Available c (fun x => (a x).length) m B := by
    intro β d f src i j hi hj li lj
    apply replaceItem (h.2 src hi hj li lj)
    intro x
    simp [B,li,lj]
  obtain ⟨A,hA,eq⟩ := cells e readable
  obtain ⟨k,hk,ke⟩ := h.1
  refine ⟨k,A,MatrixEncoding.machine_of_unary hk,hA,fun x => ?_⟩
  rw [ke,Lax641446.EliminationWriters.rows]
  apply List.ext_getElem (by simp)
  intro i ha hi
  rw [List.getElem_map,List.getElem_range]
  funext j
  simpa [B,hi] using eq x i hi j j.isLt

theorem localRows (e : Fin q ≃ K) (hr : 2≤r) (hq : r≤q) (u : Option K)
    (hn : Small c n) (hN : Small c (fun x => r^(n x))) (hH : Small c (fun x => bound r (n x)))
    (hl : Small c (fun x => steps r (n x) q)) (hQ : Small c (fun x => q^(steps r (n x) q)))
    (hc : Small c (fun x => columnHeight r (n x) q))
    (i : ∀ x, Fin (r^(n x))) (hi : Small c (fun x => (i x).val)) :
    Rows c (fun x => dimension r (n x)) (fun x =>
      Lax641446.TowerEquationList.rows (by omega : 0<r) (n x) q (bound r (n x)) u (i x)) := by
  let j := fun x => finFunctionFinEquiv.symm (i x)
  let D := fun x => dimension r (n x)
  let L := fun x => 1+D x*columnHeight r (n x) q+1
  let A := fun x => columns (by omega : 0<r) q (bound r (n x)) (width r (bound r (n x))) u (j x)
  let h := fun x => allowance r (n x)+pole r u*q^(steps r (n x) q)
  have dim : Small c D := hN.mul (((Small.const (r+1)).mul hH).add (Small.const 1))
  have precision : Small c L := ((Small.const 1).add (dim.mul hc)).add (Small.const 1)
  have shift : Small c (fun x => exponent r (n x)) := by
    simp only [exponent,pow_succ]
    exact (hn.mul (Small.const r)).mul (hN.mul (Small.const r))
  have allowed : Small c h :=
    ((hN.sub (Small.const 1)).mul shift).add ((Small.const (pole r u)).mul hQ)
  have hj : Small c (fun x => (finFunctionFinEquiv (j x)).val) := by simpa [j] using hi
  have a := Lax641446.ColumnWriters.columns_fp e c r hr L n u j precision.machine hn.machine
    hN.machine hH.machine hl.machine hQ.machine hj.machine
  have valid (x : α) (t : Fin (D x)) : (A x t).valid := by
    obtain ⟨P,_,_⟩ := Lax641446.TowerField.evaluable (AlgebraicClosure K) r hr (n x)
    let z := decode r (n x) (width r (bound r (n x))) t
    exact (Lax641446.TowerPowerColumns.local_column (algebraMap K (AlgebraicClosure K)) r hr (n x) P
      q (steps r (n x) q) (bound r (n x)) z.2.val u (j x) z.1).1
  have room (x : α) : Dense.first (denominator (A x)) < L x := by
    apply Nat.lt_succ_of_le
    have le := Lax641446.TowerNegativeRows.row_bound (A x) 0 (columnHeight r (n x) q)
      (fun t => (le_max_right _ _).trans (Lax641446.TowerMatrixSize.height hr hq _ u (j x) t))
    simpa only [count,Nat.sub_zero,D,dimension] using le
  obtain ⟨len,cells⟩ := Lax641446.LocalBlockWriters.block e c L D h A precision.machine dim.machine
    allowed.machine a valid room
  have form (x : α) : Lax641446.TowerEquationList.rows (by omega : 0<r) (n x) q (bound r (n x)) u (i x) =
      List.ofFn (fun p : Fin (count (A x) (h x)) => entry (A x) p) := by
    simp only [Lax641446.TowerEquationList.rows,RowElimination.tabulate_eq]
    rfl
  simp only [form]
  refine ⟨by simpa only [List.length_ofFn] using small len,?_⟩
  intro β d f src v w hv hw lv lw
  have lv' (x : β) : v x<count (A (f x)) (h (f x)) := by simpa using lv x
  apply replaceItem (available cells src hv hw lv' lw)
  intro x
  dsimp only
  rw [dif_pos (lw x),List.getElem_ofFn]

/--
---
conclusion: Lax641446.SystemWriters.equations
---
At each fixed place and each monomial, use the polynomial height
bound for a precision exceeding the denominator order. The local
columns have nonzero denominators by the chart calculation. Prefix
sums of the block sizes locate the requested row, preserving the
specified order even when some blocks have no rows.
-/
theorem equations {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2) : System e s := by
  let r := 2^s
  have hr : 2≤r := Nat.one_lt_pow pos.ne' (by decide)
  have hq : r≤q := by rw [size,pow_two]; exact Nat.le_mul_of_pos_right r (by omega)
  let n := fun F => level s (Lax641446.FormulaAddresses.width F)
  obtain ⟨hn,hN,hH,_,hl,hQ,_,hc,_⟩ := Lax641446.TowerParameterWriters.parameters r q hr
  let blocks := fun F (u : Option K) => (List.finRange (r^(n F))).flatMap
    (Lax641446.TowerEquationList.rows (by omega : 0<r) (n F) q (bound r (n F)) u)
  have each (u : Option K) :
      Rows encodeFormula (fun F => dimension r (n F)) (fun F => blocks F u) := by
    apply flatten (n:=fun F => r^(n F)) (small hN)
    intro β d f src i hi
    exact localRows e hr hq u ((small hn).pull src) ((small hN).pull src)
      ((small hH).pull src) ((small hl).pull src) ((small hQ).pull src) ((small hc).pull src) i hi
  have all (places : List (Option K)) :
      Rows encodeFormula (fun F => dimension r (n F)) (fun F => places.flatMap (blocks F)) := by
    induction places with
    | nil =>
      refine ⟨Small.const 0,?_⟩
      intro β d f src i j hi hj li lj
      exact ⟨fun _ => 0,FieldLoops.Fast.const 0,fun x => (Nat.not_lt_zero _ (li x)).elim⟩
    | cons u us ih => exact append (each u) ih
  exact assemble e (all (Lax641446.TowerEquationList.places e r))

/--
---
conclusion: Lax641446.SystemWriters.pencil
---
Combine the machine for the ordered system with elimination,
tuple evaluation and normalization. All inputs to this composition
are computed from the formula and the two requested indices.
-/
theorem pencil {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) : Pencil e s :=
  Lax641446.TowerPencilWriters.compile e s pos size room (Lax641446.SystemWriters.equations e s pos size)

end Lax641446Proofs.SystemWriters
