import Lax641446.CompanionMatrices
import Lax641446Proofs.FractionArrays

namespace Lax641446Proofs.CompanionMatrices
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerCompanion
open Lax641446.TowerPolynomialData Lax641446.CompanionMatrices
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.FractionArrays

variable {α β K : Type} {c : α → BitString} {d : β → BitString} {f : β → α}
variable {L n k h : α → ℕ} {q r : ℕ} {e : Fin q ≃ K}

def Named (c : α → BitString) {n : α → ℕ} (i : ∀ x, Index r (n x)) :=
  Small c (fun x => (finFunctionFinEquiv (i x)).val)

theorem Named.pull {i : ∀ x, Index r (n x)} (hi : Named c i) (src : Along d c f) :
    Named (n:=fun x => n (f x)) d (fun x => i (f x)) :=
  Small.pull (n:=fun x => (finFunctionFinEquiv (i x)).val) hi src

theorem named {i : ∀ x, Fin (r^(n x))} (hi : Small c (fun x => (i x).val)) :
    Named (n:=n) c (fun x => finFunctionFinEquiv.symm (i x)) := by
  simpa only [Named,Equiv.apply_symm_apply] using hi

variable [Field K] {b : α → Fraction K} {A B : ∀ x, Entries r (n x)}

def Square (c : α → BitString) (L : α → ℕ) (b : α → Fraction K) {r : ℕ}
    {n : α → ℕ} (A : ∀ x, Entries r (n x)) :=
  ∀ ⦃β : Type⦄ ⦃d : β → BitString⦄ ⦃f : β → α⦄, Along d c f →
    ∀ ⦃i j : ∀ x, Index r (n (f x))⦄, Named (n:=fun x => n (f x)) d i →
      Named (n:=fun x => n (f x)) d j →
      Ratio d (fun x => L (f x)) (fun x => Fraction.run (b (f x)) (b (f x)).inv
        (A (f x) (i x) (j x)))

theorem Square.pull (ha : Square c L b A) (src : Along d c f) :
    Square (n:=fun x => n (f x)) d (fun x => L (f x)) (fun x => b (f x))
      (fun x => A (f x)) :=
  fun {_ _ _} u {_ _} hi hj => ha (src.trans u) hi hj

def Batch (c : α → BitString) (L : α → ℕ) (b : α → Fraction K) {r : ℕ} {n h : α → ℕ}
    (P : ∀ x, Fin (h x) → Entries r (n x)) :=
  ∀ ⦃β : Type⦄ ⦃d : β → BitString⦄ ⦃f : β → α⦄, Along d c f →
    ∀ (t : ∀ x, Fin (h (f x))), Small d (fun x => (t x).val) →
      Square (n:=fun x => n (f x)) d (fun x => L (f x)) (fun x => b (f x))
        (fun x => P (f x) (t x))

theorem packed {P : ∀ x, Fin (h x) → Entries r (n x)}
    (hn : Small c (fun x => r^(n x))) :
    Batch c L b P ↔ Vector c L (fun x => h x*r^(n x)*r^(n x))
      (fun x => pack (b x) (P x)) := by
  constructor
  · intro hp β d f src t ht
    let u := fun x => finProdFinEquiv.symm (t x)
    let v := fun x => finProdFinEquiv.symm (u x).1
    have N := hn.pull src
    have t' : Small d (fun x => (v x).1.val) := (ht.div N).div N
    have i : Small d (fun x => (v x).2.val) := (ht.div N).mod N
    have j : Small d (fun x => (u x).2.val) := ht.mod N
    exact hp src (fun x => (v x).1) t' (Along.refl d)
      (named (n:=fun x => n (f x)) (i:=fun x => (v x).2) i)
      (named (n:=fun x => n (f x)) (i:=fun x => (u x).2) j)
  · intro hp β d f src t ht γ w g sub i j hi hj
    let p := fun x => finProdFinEquiv
      (finProdFinEquiv (t (g x),finFunctionFinEquiv (i x)),finFunctionFinEquiv (j x))
    have N := hn.pull (src.trans sub)
    have code : Small w (fun x => (p x).val) :=
      Small.add hj (N.mul (Small.add hi (N.mul (ht.pull sub))))
    have res := hp (src.trans sub) p code
    simpa only [p,pack,Equiv.symm_apply_apply] using res

theorem single (hn : Small c (fun x => r^(n x))) :
    Square c L b A ↔ Vector c L (fun x => 1*r^(n x)*r^(n x))
      (fun x => pack (h:=1) (b x) (fun _ => A x)) := by
  rw [←packed (h:=fun _ => 1) (P:=fun x _ => A x) hn]
  exact ⟨fun h {_ _ _} src _ _ => h.pull src,
    fun h => h (Along.refl c) (fun _ => 0) (Small.const 0)⟩

theorem diagonal {t : Term} (ht : Ratio c L (fun x => Fraction.run (b x) (b x).inv t)) :
    Square (r:=r) (n:=n) c L b (fun _ => scalar t) := by
  intro β d f src i j hi hj
  apply chooseRatio (Small.eq hi hj)
  · intro γ w g u h
    have eq (x : γ) : same (i (g x)) (j (g x))=true := beq_iff_eq.mpr (Fin.ext (h x))
    simp only [scalar,eq,if_true]
    exact ht.pull (src.trans u)
  · intro γ w g u h
    have ne (x : γ) : ¬same (i (g x)) (j (g x))=true :=
      fun he => h x (congrArg Fin.val (beq_iff_eq.mp he))
    simp only [scalar,ne]
    exact Ratio.fixed _

variable [Fintype K] [CharP K 2]

theorem Square.plus (ha : Square c L b A) (hb : Square c L b B) :
    Square (n:=n) c L b (fun x => Lax641446.TowerCompanion.plus (A x) (B x)) := by
  intro β d f src i j hi hj
  exact (ha src hi hj).add (hb src hi hj)

theorem sumTerms (e : Fin q ≃ K) (hL : Small c L) (hk : Small c k) (t : ∀ x, Fin (k x) → Term)
    (ht : Vector c L k (fun x i => Fraction.run (b x) (b x).inv (t x i))) :
    Ratio c L (fun x => Fraction.run (b x) (b x).inv ((List.ofFn (t x)).foldr Term.add .zero)) := by
  have eq (x : α) (v : List Term) :
      Fraction.run (b x) (b x).inv (v.foldr Term.add .zero) =
      (v.map (Fraction.run (b x) (b x).inv)).foldr Fraction.add (Fraction.natural []) := by
    induction v with
    | nil => rfl
    | cons a v ih => simp only [List.foldr_cons,Fraction.run,ih,List.map_cons]
  simp only [eq,List.map_ofFn,Function.comp_def]
  exact fold e hL hk _ _ Ratio.add ht

theorem Square.prod (e : Fin q ≃ K) (hL : Small c L) (hn : Small c (fun x => r^(n x)))
    (ha : Square c L b A) (hb : Square c L b B) :
    Square (n:=n) c L b (fun x => product (A x) (B x)) := by
  intro β d f src i j hi hj
  unfold product
  apply sumTerms e (hL.pull src) (hn.pull src)
  intro γ w g u t ht
  have h := named (n:=fun x => n (f (g x))) (i:=t) ht
  exact (ha (src.trans u) (hi.pull u) h).mul (hb (src.trans u) h (hj.pull u))

omit [CharP K 2] in
theorem loop (e : Fin q ≃ K) (hL : Small c L) (hn : Small c (fun x => r^(n x))) (hk : Small c k)
    (M : ∀ x, ℕ → Entries r (n x))
    (init : Square (n:=n) c L b (fun x => M x 0))
    (step : ∀ {β : Type} {d : β → BitString} {f : β → α} {i : β → ℕ}, Along d c f →
      Small d i → (∀ x, i x<k (f x)) →
      Square (n:=fun x => n (f x)) d (fun x => L (f x)) (fun x => b (f x))
        (fun x => M (f x) (i x)) →
      Square (n:=fun x => n (f x)) d (fun x => L (f x)) (fun x => b (f x))
        (fun x => M (f x) (i x+1))) :
    Square (n:=n) c L b (fun x => M x (k x)) := by
  have size := ((Small.const 1).mul hn).mul hn
  apply (single hn).mpr
  apply evolve e hL size hk (fun x _ => 1*r^(n x)*r^(n x))
    (fun x t => pack (h:=1) (b x) (fun _ => M x t)) (fun _ _ _ => le_rfl)
    (fun src _ _ => size.pull src) ((single hn).mp init)
  intro β d f i src hi lt prev
  have equiv := single (n:=fun x => n (f x)) (b:=fun x => b (f x))
    (A:=fun x => M (f x) (i x)) (L:=fun x => L (f x)) (hn.pull src)
  exact (single (n:=fun x => n (f x)) (hn.pull src)).mp (step src hi lt (equiv.mpr prev))

theorem Square.pow (e : Fin q ≃ K) (hL : Small c L) (hn : Small c (fun x => r^(n x)))
    (ha : Square c L b A) (hk : Small c k) :
    Square (n:=n) c L b (fun x => power (A x) (k x)) := by
  apply loop e hL hn hk (fun x => power (A x))
  · exact diagonal (t:=.one) (Ratio.fixed (Fraction.natural [1]))
  intro β d f i src _ _ prev
  exact Square.prod e (hL.pull src) (hn.pull src) prev (ha.pull src)

/--
---
conclusion: Lax641446.CompanionMatrices.powers
---
Decode both monomial indices and evaluate the matrix product
by folding the products of entries from right to left. The array
iteration from the identity computes the expressions for every
power with the original coefficient precision.
-/
theorem powers {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (r : ℕ) (L n k : α → ℕ)
    (b : α → Fraction K) (A : ∀ x, Entries r (n x))
    (hL : Polytime c unary L) (hn : Polytime c unary (fun x => r^(n x)))
    (hk : Polytime c unary k) (ha : Read e c r L n b A) :
    Read e c r L n b (fun x => power (A x) (k x)) := by
  have N := small hn
  let m := fun x => 1*r^(n x)*r^(n x)
  have size := ((Small.const 1).mul N).mul N
  have a : Square c L b A := (single (n:=n) N).mpr
    (vector (cap:=m) (available ha) (fun _ => le_rfl))
  exact ((single (n:=n) N).mp (Square.pow e (small hL) N a (small hk))).store e m size

end Lax641446Proofs.CompanionMatrices
