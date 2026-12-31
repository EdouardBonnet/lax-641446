import Lax641446.DenseWriters
import Lax641446Proofs.ArrayWriters
import Lax641446Proofs.TowerPolynomialData

namespace Lax641446Proofs.DenseWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.ArrayWriters
open Lax641446.TowerPolynomialData Lax641446.DenseWriters Lax641446.MatrixIteration
open Lax641446Proofs.ArrayWriters Lax641446Proofs.FieldLoops
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

variable {α β K : Type} {q : ℕ} {e : Fin q ≃ K} {c : α → BitString} {d : β → BitString}
variable {f : β → α} {L k : α → ℕ}

theorem replaceItem {p v : α → K} (h : Item c p) (eq : ∀ x, p x=v x) : Item c v :=
  funext eq ▸ h

def indexed (c : α → BitString) (k : α → ℕ) (p : (x : α) × Fin (k x)) :=
  pair (c p.1) (List.replicate p.2.val true)

theorem indices (c : α → BitString) (k : α → ℕ) :
    Along (indexed c k) c Sigma.fst ∧ Small (indexed c k) (fun p => p.2.val) := by
  exact ⟨⟨_,Cobham.fstBlock_mem_FP,fun p => pairFst_pair _ _⟩,
    ⟨_,UnaryFn.index,fun p => by simp [indexed]⟩⟩

variable [Field K]

def Plain (c : α → BitString) (L : α → ℕ) (a : α → Dense K) :=
  ∀ ⦃β : Type⦄ ⦃d : β → BitString⦄ ⦃f : β → α⦄, Along d c f →
    ∀ ⦃i : β → ℕ⦄, Small d i → (∀ x, i x<L (f x)) →
      Item d (fun x => Dense.coeff (a (f x)) (i x))

def Ratio (c : α → BitString) (L : α → ℕ) (a : α → Fraction K) :=
  Plain c L (fun x => (a x).num) ∧ Plain c L (fun x => (a x).den)

variable {a b : α → Dense K} {u v : α → Fraction K}

theorem Plain.pull (h : Plain c L a) (g : Along d c f) :
    Plain d (fun x => L (f x)) (fun x => a (f x)) :=
  fun {_ _ _} s {_} hi => h (g.trans s) hi

theorem Ratio.pull (h : Ratio c L u) (g : Along d c f) :
    Ratio d (fun x => L (f x)) (fun x => u (f x)) := ⟨h.1.pull g,h.2.pull g⟩

theorem Plain.cons {v : α → K} (hv : Item c v) (ha : Plain c L a) :
    Plain c L (fun x => v x :: a x) := by
  intro β d f g i hi le
  have t := ha g (hi.sub (Small.const 1)) (fun x => by have := le x; omega)
  apply replaceItem (Item.ite (hi.eq (Small.const 0)) (hv.pull g) t)
  intro x
  cases i x <;> simp [Dense.coeff]

theorem Plain.nil : Plain c L (fun _ => ([] : Dense K)) := by
  intro β d f g i hi le
  exact replaceItem (Item.const 0) (fun x => by simp [Dense.coeff])

theorem Plain.fixed (p : Dense K) : Plain c L (fun _ => p) := by
  induction p with
  | nil => exact Plain.nil
  | cons v p ih => exact Plain.cons (Item.const v) ih

theorem Ratio.fixed (p : Fraction K) : Ratio c L (fun _ => p) :=
  ⟨Plain.fixed _,Plain.fixed _⟩

theorem Ratio.inv (h : Ratio c L u) : Ratio c L (fun x => (u x).inv) := ⟨h.2,h.1⟩

theorem fromRead (h : Read e c L u) : Ratio c L u := by
  have avail := available h
  constructor
  · intro β d f g i hi le
    exact avail g (Small.const 0) hi (fun _ => by simp) le
  · intro β d f g i hi le
    exact avail g (Small.const 1) hi (fun _ => by simp) le

variable [Fintype K]

theorem Ratio.read (e : Fin q ≃ K) (h : Ratio c L u) : Read e c L u := by
  apply cells
  intro β d f g i j hi hj _ le
  apply replaceItem (Item.ite (hi.eq (Small.const 0)) (h.1 g hj le) (h.2 g hj le))
  intro x
  dsimp only; split <;> rfl

theorem Plain.add (ha : Plain c L a) (hb : Plain c L b) :
    Plain c L (fun x => Dense.add (a x) (b x)) := by
  intro β d f g i hi le
  apply replaceItem (Item.bin (·+·) (ha g hi le) (hb g hi le))
  intro x
  simp only [←Lax641446.TowerPolynomialData.coefficient,TowerPolynomialData.poly_add,Polynomial.coeff_add]

theorem Plain.neg (ha : Plain c L a) : Plain c L (fun x => Dense.neg (a x)) := by
  intro β d f g i hi le
  apply replaceItem (Item.bin (fun x _ : K => -x) (ha g hi le) (Item.const 0))
  intro x
  simp only [←Lax641446.TowerPolynomialData.coefficient,TowerPolynomialData.poly_neg,Polynomial.coeff_neg]

theorem Ratio.neg (ha : Ratio c L u) : Ratio c L (fun x => (u x).neg) := ⟨ha.1.neg,ha.2⟩

variable [CharP K 2]

theorem sumItems (hk : Small c k) (a : (x : α) → Fin (k x) → K)
    (h : Item (indexed c k) (fun p => a p.1 p.2)) :
    Item c (fun x => ∑ i, a x i) := by
  obtain ⟨N,hN,ne⟩ := hk
  obtain ⟨g,hg,ge⟩ := h
  let t := fun z i => g (pair z (List.replicate i true))
  have ht : Fast (fun w => t (pairFst w) (pairSnd w).length) := by
    intro v
    exact (hg v).comp (Cobham.pairFn_mem_FP Cobham.fstBlock_mem_FP UnaryFn.index.mem_FP)
  refine ⟨_,sums hN ht,fun x => ?_⟩
  rw [ne,Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => ge ⟨x,i⟩

theorem Plain.mul (ha : Plain c L a) (hb : Plain c L b) :
    Plain c L (fun x => Dense.mul (a x) (b x)) := by
  intro β d f g i hi le
  let body := fun x (j : Fin (i x+1)) =>
    Dense.coeff (a (f x)) j * Dense.coeff (b (f x)) (i x-j.val)
  have term : Item (indexed d (fun x => i x+1)) (fun p => body p.1 p.2) := by
    obtain ⟨s,j⟩ := indices d (fun x => i x+1)
    have l (p : (x : β) × Fin (i x+1)) : p.2.val<L (f p.1) := by
      have := le p.1
      omega
    exact Item.bin (·*·) (ha (g.trans s) j l)
      (hb (g.trans s) ((hi.pull s).sub j) (fun p => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (le p.1)))
  apply replaceItem (sumItems (hi.add (Small.const 1)) body term)
  intro x
  simp only [body,←Lax641446.TowerPolynomialData.coefficient,TowerPolynomialData.poly_mul,
    Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range]

theorem Ratio.mul (ha : Ratio c L u) (hb : Ratio c L v) :
    Ratio c L (fun x => (u x).mul (v x)) := ⟨ha.1.mul hb.1,ha.2.mul hb.2⟩

theorem Ratio.add (ha : Ratio c L u) (hb : Ratio c L v) :
    Ratio c L (fun x => (u x).add (v x)) :=
  ⟨(ha.1.mul hb.2).add (hb.1.mul ha.2),ha.2.mul hb.2⟩

omit [CharP K 2] in
theorem Ratio.loop (e : Fin q ≃ K) (hL : Small c L) (hk : Small c k)
    (A : α → ℕ → Fraction K) (init : Ratio c L (fun x => A x 0))
    (step : ∀ {β : Type} {d : β → BitString} {f : β → α} {i : β → ℕ}, Along d c f →
      Small d i → (∀ x, i x<k (f x)) →
      Ratio d (fun x => L (f x)) (fun x => A (f x) (i x)) →
      Ratio d (fun x => L (f x)) (fun x => A (f x) (i x+1))) :
    Ratio c L (fun x => A x (k x)) := by
  let M : α → ℕ → Grid K := fun x t i =>
    Dense.coeff (if i=0 then (A x t).num else (A x t).den)
  obtain ⟨src,time,current⟩ := prior e c (fun _ => 2) L k M hL
  have prev : Ratio (snapshot e c (fun _ => 2) L k M) (fun p => L p.1)
      (fun p => A p.1 p.2) := fromRead (e:=e) (cells e current)
  have next := step src time (fun p => p.2.isLt) prev
  exact fromRead (Lax641446.ArrayWriters.iterate e c (fun _ => 2) L k M (Small.const 2).machine
    hL.machine hk.machine (init.read e) (next.read e))

theorem Ratio.pow (e : Fin q ≃ K) (hL : Small c L) (hu : Ratio c L u) (hk : Small c k) :
    Ratio c L (fun x => (u x).pow (k x)) := by
  apply Ratio.loop e hL hk (fun x i => (u x).pow i) (Ratio.fixed ⟨[1],[1]⟩)
  intro β d f i g _ _ h
  exact h.mul (hu.pull g)

/--
---
conclusion: Lax641446.DenseWriters.arithmetic
---
The coefficient of a product at index j is a field sum indexed
from 0 through j. Both inputs therefore need only the original
precision. Cross multiplication gives the numerator of a sum,
and exchanging the rows gives the reciprocal.
-/
theorem arithmetic {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L : α → ℕ) (a b : α → Fraction K)
    (ha : Read e c L a) (hb : Read e c L b) :
    Read e c L (fun x => (a x).add (b x)) ∧ Read e c L (fun x => (a x).mul (b x)) ∧
    Read e c L (fun x => (a x).neg) ∧ Read e c L (fun x => (a x).inv) :=
  let u := fromRead ha
  let v := fromRead hb
  ⟨(u.add v).read e,(u.mul v).read e,u.neg.read e,u.inv.read e⟩

/--
---
conclusion: Lax641446.DenseWriters.power
---
Store the two coefficient rows of the running power. Start with
one and multiply by the input at each step. Coefficient convolution
at the same precision is exact for every such update.
-/
theorem power {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L k : α → ℕ) (a : α → Fraction K)
    (hL : Polytime c unary L) (hk : Polytime c unary k) (ha : Read e c L a) :
    Read e c L (fun x => (a x).pow (k x)) :=
  (Ratio.pow e (small hL) (fromRead ha) (small hk)).read e

end Lax641446Proofs.DenseWriters
