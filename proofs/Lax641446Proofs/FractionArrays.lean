import Lax641446.FractionArrays
import Lax641446Proofs.DenseWriters

namespace Lax641446Proofs.FractionArrays
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.ArrayWriters
open Lax641446.MatrixIteration Lax641446.TowerPolynomialData Lax641446.FractionArrays
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.FieldLoops
open scoped Classical

variable {α β K : Type} {c : α → BitString} {d : β → BitString} {f : β → α}
variable {L n k cap : α → ℕ} {q : ℕ} {e : Fin q ≃ K}

theorem chooseItem {p : α → Prop} (hp : Test c p) {a : α → K}
    (yes : ∀ {β : Type} {d : β → BitString} {f : β → α}, Along d c f →
      (∀ x, p (f x)) → Item d (fun x => a (f x)))
    (no : ∀ {β : Type} {d : β → BitString} {f : β → α}, Along d c f →
      (∀ x, ¬ p (f x)) → Item d (fun x => a (f x))) : Item c a := by
  have up (p : α → Prop) : Along (fun x : Subtype p => c x.val) c Subtype.val :=
    ⟨_,Lax323828Proofs.PCPFoundation.Complexity.id_mem_FP,fun _ => rfl⟩
  obtain ⟨u,hu,eq⟩ := yes (up p) (fun x => x.property)
  obtain ⟨v,hv,he⟩ := no (up (fun x => ¬p x)) (fun x => x.property)
  obtain ⟨w,hw,we⟩ := hp
  refine ⟨_,Fast.ite hw hu hv,fun x => ?_⟩
  by_cases h : p x
  · exact (if_pos ((we x).mpr h)).trans (eq ⟨x,h⟩)
  · exact (if_neg (mt (we x).mp h)).trans (he ⟨x,h⟩)

variable [Field K] {a : ∀ x, Fin (n x) → Fraction K}

theorem choosePlain {p : α → Prop} (hp : Test c p) {a : α → Dense K}
    (yes : ∀ {β : Type} {d : β → BitString} {f : β → α}, Along d c f →
      (∀ x, p (f x)) → Plain d (fun x => L (f x)) (fun x => a (f x)))
    (no : ∀ {β : Type} {d : β → BitString} {f : β → α}, Along d c f →
      (∀ x, ¬ p (f x)) → Plain d (fun x => L (f x)) (fun x => a (f x))) :
    Plain c L a := by
  intro β d f src i hi h
  apply chooseItem (hp.pull src)
  · intro γ b g u t
    exact yes (src.trans u) t (Along.refl b) (hi.pull u) (fun x => h _)
  · intro γ b g u t
    exact no (src.trans u) t (Along.refl b) (hi.pull u) (fun x => h _)

theorem chooseRatio {p : α → Prop} (hp : Test c p) {a : α → Fraction K}
    (yes : ∀ {β : Type} {d : β → BitString} {f : β → α}, Along d c f →
      (∀ x, p (f x)) → Ratio d (fun x => L (f x)) (fun x => a (f x)))
    (no : ∀ {β : Type} {d : β → BitString} {f : β → α}, Along d c f →
      (∀ x, ¬ p (f x)) → Ratio d (fun x => L (f x)) (fun x => a (f x))) :
    Ratio c L a :=
  ⟨choosePlain hp (fun h t => (yes h t).1) (fun h t => (no h t).1),
    choosePlain hp (fun h t => (yes h t).2) (fun h t => (no h t).2)⟩

def Vector (c : α → BitString) (L n : α → ℕ) (a : ∀ x, Fin (n x) → Fraction K) :=
  ∀ ⦃β : Type⦄ ⦃d : β → BitString⦄ ⦃f : β → α⦄, Along d c f →
    ∀ (i : ∀ x, Fin (n (f x))), Small d (fun x => (i x).val) →
      Ratio d (fun x => L (f x)) (fun x => a (f x) (i x))

theorem vector (h : Available c (fun x => cap x * 2) L (fun x => array (a x)))
    (le : ∀ x, n x≤cap x) : Vector c L n a := by
  intro β d f src i hi
  have hlt (x : β) := (i x).isLt.trans_le (le (f x))
  constructor
  · intro γ b g u j hj lt
    apply replaceItem (h (src.trans u) ((hi.mul (Small.const 2)).pull u) hj
      (fun x => by have := hlt (g x); dsimp; omega) lt)
    intro x
    simp [array]
  · intro γ b g u j hj lt
    apply replaceItem (h (src.trans u) (((hi.mul (Small.const 2)).add (Small.const 1)).pull u)
      hj (fun x => by have := hlt (g x); dsimp; omega) lt)
    intro x
    have div (j : ℕ) : (j*2+1)/2=j := by omega
    have mod (j : ℕ) : (j*2+1)%2=1 := by omega
    simp [array,div,mod]

variable [Fintype K]

theorem Vector.store (e : Fin q ≃ K) (cap : α → ℕ) (hn : Small c n) (h : Vector c L n a) :
    Cells e c (fun x => cap x * 2) L (fun x => array (a x)) := by
  apply cells
  intro β d f src i j hi hj _ lt
  have half := hi.div (Small.const 2)
  apply chooseItem (half.lt (hn.pull src))
  · intro γ b g u ok
    have r := h (src.trans u) (fun x => ⟨_,ok x⟩) (half.pull u)
    have num := r.1 (Along.refl b) (hj.pull u) (fun x => lt (g x))
    have den := r.2 (Along.refl b) (hj.pull u) (fun x => lt (g x))
    apply replaceItem (Item.ite (((hi.mod (Small.const 2)).pull u).eq (Small.const 0)) num den)
    intro x
    dsimp only [array,id_eq]
    rw [dif_pos (ok x)]
    split <;> rfl
  · intro γ b g u no
    exact replaceItem (Item.const 0) (fun x => by dsimp only [array]; rw [dif_neg (no x)])

theorem evolve (e : Fin q ≃ K) (hL : Small c L) (hcap : Small c cap) (hk : Small c k)
    (N : α → ℕ → ℕ) (A : ∀ x t, Fin (N x t) → Fraction K)
    (within : ∀ x t, t≤k x → N x t≤cap x)
    (size : ∀ {β : Type} {d : β → BitString} {f : β → α} {i : β → ℕ}, Along d c f →
      Small d i → (∀ x, i x≤k (f x)) → Small d (fun x => N (f x) (i x)))
    (init : Vector c L (fun x => N x 0) (fun x => A x 0))
    (step : ∀ {β : Type} {d : β → BitString} {f : β → α} {i : β → ℕ}, Along d c f →
      Small d i → (∀ x, i x<k (f x)) →
      Vector d (fun x => L (f x)) (fun x => N (f x) (i x)) (fun x => A (f x) (i x)) →
      Vector d (fun x => L (f x)) (fun x => N (f x) (i x+1)) (fun x => A (f x) (i x+1))) :
    Vector c L (fun x => N x (k x)) (fun x => A x (k x)) := by
  let M := fun x t => array (A x t)
  obtain ⟨src,time,current⟩ := prior e c (fun x => cap x*2) L k M hL
  have now := vector (α:=(x : α) × Fin (k x)) (n:=fun p => N p.1 p.2) (a:=fun p => A p.1 p.2) (cap:=fun p => cap p.1)
    current (fun p => within _ _ p.2.isLt.le)
  have next := step src time (fun p => p.2.isLt) now
  have sz := size src (time.add (Small.const 1)) (fun p => p.2.isLt)
  have zero := size (Along.refl c) (Small.const 0) (fun _ => Nat.zero_le _)
  have out := Lax641446.ArrayWriters.iterate e c (fun x => cap x*2) L k M
    (hcap.mul (Small.const 2)).machine hL.machine hk.machine (init.store e cap zero)
    (next.store e (fun p => cap p.1) sz)
  exact vector (cap:=cap) (available out) (fun x => within _ _ le_rfl)

def suffix {δ τ : Type} {n : ℕ} (op : δ → τ → τ) (zero : τ)
    (v : Fin n → δ) (t : ℕ) := ((List.ofFn v).drop (n-t)).foldr op zero

theorem initial {δ τ : Type} {n : ℕ} (op : δ → τ → τ) (zero : τ) (v : Fin n → δ) :
    suffix op zero v 0=zero := by
  simp [suffix,List.drop_eq_nil_of_le]

theorem advance {δ τ : Type} {n : ℕ} (op : δ → τ → τ) (zero : τ) (v : Fin n → δ) (t : ℕ)
    (ht : t<n) : suffix op zero v (t+1)=op (v ⟨n-(t+1),by omega⟩) (suffix op zero v t) := by
  have h : n-(t+1)<(List.ofFn v).length := by rw [List.length_ofFn]; omega
  rw [suffix,List.drop_eq_getElem_cons h,List.getElem_ofFn,List.foldr_cons,
    show n-(t+1)+1=n-t by omega]
  rfl

theorem fold (e : Fin q ≃ K) (hL : Small c L) (hn : Small c n)
    (op : Fraction K → Fraction K → Fraction K) (zero : Fraction K)
    (rule : ∀ {β : Type} {d : β → BitString} {len : β → ℕ} {p v : β → Fraction K},
      Ratio d len p → Ratio d len v → Ratio d len (fun x => op (p x) (v x)))
    (h : Vector c L n a) : Ratio c L (fun x => (List.ofFn (a x)).foldr op zero) := by
  have res : Ratio c L (fun x => suffix op zero (a x) (n x)) := by
    apply Ratio.loop e hL hn (fun x => suffix op zero (a x))
    · simp only [initial]
      exact Ratio.fixed _
    intro β d f i src hi lt prev
    let j : ∀ x, Fin (n (f x)) := fun x => ⟨n (f x)-(i x+1),by have := lt x; omega⟩
    have v := h src j ((hn.pull src).sub (hi.add (Small.const 1)))
    simp only [fun x => advance op zero (a (f x)) (i x) (lt x)]
    exact rule v prev
  simpa [suffix] using res

/--
---
conclusion: Lax641446.FractionArrays.multiply
---
Start with the unit fraction and process the coefficient pairs
in reverse order. At each step an exact convolution at the given
precision yields the next pair. The resulting fold agrees with
the ordered product used to clear the denominators.
-/
theorem multiply {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L n : α → ℕ) (a : ∀ x, Fin (n x) → Fraction K)
    (hL : Polytime c unary L) (hn : Polytime c unary n) (ha : Read e c L n a) :
    Lax641446.DenseWriters.Read e c L
      (fun x => (List.ofFn (a x)).foldr Fraction.mul (Fraction.natural [1])) := by
  have v := vector (cap:=n) (n:=n) (a:=a) (available ha) (fun _ => le_rfl)
  exact (fold e (small hL) (small hn) _ _ Ratio.mul v).read e

end Lax641446Proofs.FractionArrays
