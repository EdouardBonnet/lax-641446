import Lax641446.CompanionStages
import Lax641446Proofs.CompanionMatrices

namespace Lax641446Proofs.CompanionStages
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerCompanion
open Lax641446.TowerPolynomialData Lax641446.CompanionMatrices Lax641446.CompanionStages
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.FractionArrays
open Lax641446Proofs.CompanionMatrices
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

variable {α β K : Type} {c : α → BitString} {d : β → BitString} {f : β → α}
variable {L n k h : α → ℕ} {q r : ℕ} {e : Fin q ≃ K}

theorem changeTest {p v : α → Prop} (t : Test c p) (eq : ∀ x, p x ↔ v x) : Test c v :=
  (funext fun x => propext (eq x)) ▸ t

theorem both {p v : α → Prop} (t : Test c p) (u : Test c v) : Test c (fun x => p x ∧ v x) := by
  obtain ⟨g,hg,eq⟩ := t
  obtain ⟨w,hw,we⟩ := u
  exact ⟨_,hg.and hw,fun x => by simp [eq,we]⟩

theorem agree {i j : ∀ x, Index r (n x)} (hi : Named c i) (hj : Named c j) :
    Test c (fun x => same (i x) (j x)=true) := by
  apply changeTest (Small.eq hi hj)
  intro x
  exact Fin.val_inj.trans beq_iff_eq.symm

theorem head {i : ∀ x, Index r (n x+1)} (hi : Named (n:=fun x => n x+1) c i) :
    Small c (fun x => (i x 0).val) := by
  have eq (x : α) : (i x 0).val=(finFunctionFinEquiv (i x)).val%r := by
    have h := congrArg (fun v : Index r (n x+1) => (v 0).val)
      (finFunctionFinEquiv.symm_apply_apply (i x))
    change (finFunctionFinEquiv (i x)).val / r^0 % r = _ at h
    simpa using h.symm
  simp only [eq]
  exact Small.mod hi (Small.const r)

theorem tail {i : ∀ x, Index r (n x+1)} (hi : Named (n:=fun x => n x+1) c i) :
    Named (n:=n) c (fun x => Fin.tail (i x)) := by
  have eq (x : α) : (finFunctionFinEquiv (Fin.tail (i x))).val =
      (finFunctionFinEquiv (i x)).val/r := by
    let p := finFunctionFinEquiv (i x)
    have pos : 0<r := (i x 0).isLt.bot_lt
    let a : Fin (r^(n x)) := ⟨p.val/r,(Nat.div_lt_iff_lt_mul pos).mpr (by rw [←pow_succ]; exact p.isLt)⟩
    have h : Fin.tail (i x) = finFunctionFinEquiv.symm a := by
      funext j
      apply Fin.ext
      have spec := congrArg (fun v : Index r (n x+1) => (v j.succ).val)
        (finFunctionFinEquiv.symm_apply_apply (i x))
      change p.val/r^(j.val+1)%r = (i x j.succ).val at spec
      change (i x j.succ).val = (p.val/r)/r^j.val%r
      rw [←spec,Nat.div_div_eq_div_mul,pow_succ' r j.val]
    rw [h,Equiv.apply_symm_apply]
  simp only [Named,eq]
  exact Small.div hi (Small.const r)

variable [Field K] {b : α → Fraction K} {A : ∀ x, Entries r (n x)}

theorem liftSquare (ha : Square c L b A) :
    Square (n:=fun x => n x+1) c L b (fun x => lift (A x)) := by
  intro β d f src i j hi hj
  have he : Test d (fun x => i x 0=j x 0) :=
    changeTest ((head (n:=fun x => n (f x)) hi).eq (head (n:=fun x => n (f x)) hj))
      (fun _ => Fin.val_inj)
  apply chooseRatio he
  · intro γ w g u eq
    simp only [lift,eq,if_true]
    exact (ha src (tail (n:=fun x => n (f x)) hi) (tail (n:=fun x => n (f x)) hj)).pull u
  · intro γ w g u ne
    simp only [lift,ne,if_false,Fraction.run]
    exact Ratio.fixed _

theorem binary {p : α → Prop} [DecidablePred p] (hp : Test c p) :
    Ratio c L (fun x => Fraction.run (b x) (b x).inv (if p x then .one else .zero)) := by
  apply chooseRatio hp
  · intro β d f src yes
    simp only [yes,if_true,Fraction.run]
    exact Ratio.fixed _
  · intro β d f src no
    simp only [no,if_false,Fraction.run]
    exact Ratio.fixed _

variable [Fintype K] [CharP K 2]

theorem companionSquare (ha : Square c L b A) :
    Square (n:=fun x => n x+1) c L b (fun x => companion (A x)) := by
  intro β d f src i j hi hj
  have a := head (n:=fun x => n (f x)) hi
  have a' := tail (n:=fun x => n (f x)) hi
  have j' := (head (n:=fun x => n (f x)) hj).add (Small.const 1)
  have c' := tail (n:=fun x => n (f x)) hj
  have t := agree a' c'
  apply chooseRatio (j'.lt (Small.const r))
  · intro γ w g u yes
    simp only [companion,yes,if_true]
    exact binary ((both (a.eq j') t).pull u)
  · intro γ w g u no
    simp only [companion,no,if_false,Fraction.run]
    apply Ratio.add
    · apply chooseRatio ((a.eq (Small.const 0)).pull u)
      · intro δ v l s eq
        simp only [eq,if_true]
        exact (ha src a' c').pull (u.trans s)
      · intro δ v l s ne
        simp only [ne,if_false,Fraction.run]
        exact Ratio.fixed _
    · exact Ratio.neg (binary ((both (a.eq (Small.const 1)) t).pull u))

omit [Fintype K] [CharP K 2] in
theorem cons {P : ∀ x, Fin (h x) → Entries r (n x)} :
    Batch (h:=fun x => h x+1) (n:=n) c L b (fun x => Fin.cons (A x) (P x)) ↔
    Square c L b A ∧ Batch c L b P := by
  constructor
  · intro H
    constructor
    · simpa only [Fin.cons_zero,id_eq] using H (Along.refl c) (fun _ => 0) (Small.const 0)
    · intro β d f src i hi
      simpa only [Fin.cons_succ] using H src (fun x => (i x).succ) (hi.add (Small.const 1))
  · rintro ⟨ha,hp⟩ β d f src t ht γ w g sub i j hi hj
    apply chooseRatio (((ht.pull sub).eq (Small.const 0)))
    · intro δ v l u yes
      have eq (x : δ) : t (g (l x))=0 := Fin.ext (yes x)
      simp only [eq,Fin.cons_zero]
      exact (ha (src.trans sub) hi hj).pull u
    · intro δ v l u no
      let a : ∀ x, Fin (h (f (g (l x)))) := fun x =>
        ⟨(t (g (l x))).val-1,by have ne := no x; have hi := (t (g (l x))).isLt; dsimp at ne hi; omega⟩
      have eq (x : δ) : t (g (l x))=(a x).succ := by
        have ne := no x
        apply Fin.ext
        dsimp [a] at *
        omega
      simp only [eq,Fin.cons_succ]
      have sq := hp (src.trans (sub.trans u)) a ((ht.pull (sub.trans u)).sub (Small.const 1))
      exact sq (Along.refl v) (hi.pull u) (hj.pull u)

theorem extendStage (e : Fin q ≃ K) (hL : Small c L) (hn : Small c (fun x => r^(n x)))
    (P : ∀ x, Stage r (n x))
    (stage : Batch (h:=fun x => n x+2) (n:=n) c L b (fun x => matrices (P x))) :
    Batch (h:=fun x => n x+1+2) (n:=fun x => n x+1) c L b
      (fun x => matrices (extend (P x))) := by
  simp only [Lax641446.CompanionStages.matrices,cons] at stage
  obtain ⟨next,inv,gen⟩ := stage
  have y := companionSquare next
  have z := liftSquare inv
  have size : Small c (fun x => r^(n x+1)) := by simp only [pow_succ]; exact hn.mul (Small.const r)
  have unit : Square (r:=r) (n:=fun x => n x+1) c L b (fun _ => scalar .one) :=
    diagonal (t:=.one) (Ratio.fixed (Fraction.natural [1]))
  have yi := Square.prod e hL size
    ((Square.pow e hL size y (Small.const (r-1))).plus unit) z
  simp only [Lax641446.CompanionStages.matrices,extend,cons]
  refine ⟨Square.prod e hL size (Square.pow e hL size y (Small.const (r+1))) z,
    (Square.pow e hL size yi (Small.const r)).plus yi,y,?_⟩
  intro β d f src i hi
  exact liftSquare (gen src i hi)

theorem lower (r : ℕ) (hr : 2≤r) (hN : Small c (fun x => r^(n x)))
    (hi : Small c k) (le : ∀ x, k x≤n x) : Small c (fun x => r^(k x)) := by
  obtain ⟨N,hN,ne⟩ := hN
  obtain ⟨I,hI,ie⟩ := hi
  refine ⟨_,(UnaryFn.const r).powMin hI hN,fun x => ?_⟩
  simp only [ne,ie,min_eq_left (Nat.pow_le_pow_right (by omega : 0<r) (le x))]

theorem generate (e : Fin q ≃ K) (r : ℕ) (hr : 2≤r)
    (hL : Small c L) (hn : Small c n) (hN : Small c (fun x => r^(n x))) (hb : Ratio c L b) :
    Batch (h:=fun x => n x+2) (n:=n) c L b (fun x => matrices (build r (n x))) := by
  let len := fun t => (t+2)*r^t*r^t
  have cap := ((hn.add (Small.const 2)).mul hN).mul hN
  apply (packed (n:=n) hN).mpr
  apply evolve e hL cap hn (fun _ => len) (fun x t => pack (b x) (matrices (build r t)))
  · intro x t ht
    have le := Nat.pow_le_pow_right (by omega : 0<r) ht
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right ht 2) le) le
  · intro β d f i src hi le
    have N := lower (n:=fun x => n (f x)) r hr (hN.pull src) hi le
    exact ((hi.add (Small.const 2)).mul N).mul N
  · have one : Small c (fun _ => r^0) := Small.const _
    apply (packed (n:=fun _ => 0) (h:=fun _ => 0+2)
      (P:=fun _ => matrices (build r 0)) one).mp
    simp only [Lax641446.CompanionStages.matrices,build,cons]
    refine ⟨diagonal (t:=.first) hb,diagonal (t:=.reciprocal) hb.inv,?_⟩
    intro β d f src i hi γ w g v l j hl hj
    constructor <;> intro δ v u _ _ _ _ <;>
      exact ⟨fun _ => 0,FieldLoops.Fast.const 0,fun x => Fin.elim0 (i (g (u x)))⟩
  · intro β d f i src hi le prev
    have N := lower (n:=fun x => n (f x)) r hr (hN.pull src) hi (fun x => (le x).le)
    have N' := lower (n:=fun x => n (f x)) r hr (hN.pull src) (hi.add (Small.const 1)) le
    have stage := (packed (n:=i) (h:=fun x => i x+2) (P:=fun x => matrices (build r (i x)))
      (b:=fun x => b (f x)) (L:=fun x => L (f x)) N).mpr prev
    exact (packed (n:=fun x => i x+1) N').mp
      (extendStage e (hL.pull src) N (fun x => build r (i x)) stage)

/--
---
conclusion: Lax641446.CompanionStages.stages
---
Quotient and remainder give the old index and the first digit.
These suffice for the block lift and the companion recurrence.
Products and powers compute the next right side and its inverse.
The number of stored matrices and their side lengths increase
with the level, so the final dimensions bound the whole iteration.
-/
theorem stages {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (r : ℕ) (hr : 2≤r) (L n : α → ℕ)
    (b : α → Fraction K) (hL : Polytime c unary L) (hn : Polytime c unary n)
    (hN : Polytime c unary (fun x => r^(n x))) (hb : Lax641446.DenseWriters.Read e c L b) :
    Lax641446.FractionArrays.Read e c L (fun x => (n x+2)*r^(n x)*r^(n x))
      (fun x => pack (b x) (matrices (build r (n x)))) := by
  have N := small hN
  have len := (((small hn).add (Small.const 2)).mul N).mul N
  exact ((packed (n:=n) N).mp (generate e r hr (small hL) (small hn) N (fromRead hb))).store e _ len

end Lax641446Proofs.CompanionStages
