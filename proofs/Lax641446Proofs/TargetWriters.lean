import Lax641446.TargetWriters
import Lax641446Proofs.PrimaryWriters

namespace Lax641446Proofs.TargetWriters
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.DemandWriters
open Lax641446.ExteriorSelection Lax641446.OrdinaryDecoding Lax641446.PrimitiveFamily
open Lax641446.PrefixLaws Lax641446.FourCalibration Lax641446.TargetWriters Lax641446.EntropyRounding
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open Lax641446.TableWriters Lax641446.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k b d l : ℕ} {A : Type} [Fintype A]

private def chooseRow (g : A → ℕ) (s : ℕ) :=
  ∑ a : A, if s % Fintype.card A = (Fintype.equivFin A a).val then g a else 0

private theorem choice (g : A → ℕ) (s : Fin (d*Fintype.card A)) :
    chooseRow g s = g ((Fintype.equivFin A).symm (finProdFinEquiv.symm s).2) := by
  let v := (finProdFinEquiv.symm s).2
  change (∑ a : A, if v.val = (Fintype.equivFin A a).val then g a else 0) = _
  simp only [Fin.val_inj,←Equiv.symm_apply_eq,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

private theorem choose_fp {g : BitString → A → ℕ} {s : BitString → ℕ}
    (hs : UnaryFn s) (hg : ∀ i, UnaryFn (fun z => g z i)) :
    UnaryFn (fun z => chooseRow (g z) (s z)) :=
  finite_sum _ _ fun i => UnaryFn.ite (FPPred.eq (hs.mod (UnaryFn.const _)) (UnaryFn.const _))
    (hg i) (UnaryFn.const 0)

private def testAt (r : Rule k l) (t : ℕ) :=
  ∑ p : Cube k → Bool, if t=code p then code (r.test p) else 0

private theorem test_fp (r : Rule k l) {t : BitString → ℕ} (ht : UnaryFn t) :
    UnaryFn (fun z => testAt r (t z)) :=
  finite_sum _ _ fun _ => UnaryFn.ite (FPPred.eq ht (UnaryFn.const _)) (UnaryFn.const _) (UnaryFn.const 0)

private def nameAt (r : Rule k l) (v : Fin k → ℕ) (i : Fin l) := (r.names i).elim 0 v

private theorem name_fp (r : Rule k l) (v : BitString → Fin k → ℕ) (hv : ∀ i, UnaryFn (fun z => v z i))
    (i : Fin l) : UnaryFn (fun z => nameAt r (v z) i) := by
  unfold nameAt
  cases r.names i with
  | none => exact UnaryFn.const 0
  | some j => exact hv j

/--
---
conclusion: Lax641446.TargetWriters.transform
---
Use the quotient to read the underlying program and the remainder to
choose an independent finite parameter. Reading a new name uses one
of the old positions or returns the padding symbol. The new truth
table is a finite lookup in the parameter and the old truth table.
-/
theorem transform (D : Draws k) (f : A → Rule k l) :
    ∃ P : Draws l, ∀ {b d : ℕ} (draw : Fin d → Program b k) (x : BitString),
      Reads D x draw → Reads P x (Lax641446.TargetWriters.attach f draw) := by
  let m := Fintype.card A
  let P : Draws l := {
    bits := D.bits
    count := fun x => D.count x * m
    query := fun x s i => chooseRow (fun a => nameAt (f a) (D.query x (s/m)) i) s
    test := fun x s => chooseRow (fun a => testAt (f a) (D.test x (s/m))) s
    bits_time := D.bits_time
    count_time := machine_of_unary ((unary_of_machine D.count_time).mul (UnaryFn.const m))
    query_time := by
      intro i
      apply indexed_one
      intro x s hx hs
      apply choose_fp hs
      intro a
      exact name_fp _ _ (fun j => call1 (D.query_time j) hx (hs.div (UnaryFn.const m))) i
    test_time := by
      apply indexed_one
      intro x s hx hs
      apply choose_fp hs
      intro a
      exact test_fp _ (call1 D.test_time hx (hs.div (UnaryFn.const m))) }
  refine ⟨P,?_⟩
  intro b d draw x h
  refine ⟨h.bits,congrArg (· * m) h.count,?_,?_⟩
  · intro s i
    let p : Fin d × Fin (Fintype.card A) := finProdFinEquiv.symm s
    let a := (Fintype.equivFin A).symm p.2
    change chooseRow (fun a => nameAt (f a) (D.query x p.1) i) s = _
    rw [choice]
    change nameAt (f a) (D.query x p.1) i = Lax641446.KeyWriters.name
      (((f a).names i).bind (draw p.1).names)
    unfold nameAt
    cases (f a).names i with
    | some j => exact h.query p.1 j
    | none =>
      change 0 = Lax641446.KeyWriters.name (none : Option (Fin b))
      rw [Lax641446.KeyWriters.name,←finSuccEquiv_zero,Equiv.symm_apply_apply]; rfl
  · intro s
    let p : Fin d × Fin (Fintype.card A) := finProdFinEquiv.symm s
    let a := (Fintype.equivFin A).symm p.2
    change chooseRow (fun a => testAt (f a) (D.test x p.1)) s = _
    rw [choice,h.test]
    change testAt (f a) (code (draw p.1).test) = code ((f a).test (draw p.1).test)
    simp [testAt,code,Fin.val_inj]

theorem uniform_joint {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty A]
    (hd : 0<d) (e : Fin d → Y) (v : Y × A → Z) :
    mapLaw (uniform (Fin (d*Fintype.card A)) ⟨⟨0,Nat.mul_pos hd Fintype.card_pos⟩⟩)
      (fun s => let p := finProdFinEquiv.symm s
                v (e p.1,(Fintype.equivFin A).symm p.2)) =
    mapLaw (joint (mapLaw (uniform (Fin d) ⟨⟨0,hd⟩⟩) e) (uniform A inferInstance)) v := by
  apply law_eq
  intro f
  rw [mean_map,mean_map,mean_joint,mean_map]
  let g (p : Fin d × Fin (Fintype.card A)) := 1/(↑(d*Fintype.card A):ℝ) *
    f (v (e p.1,(Fintype.equivFin A).symm p.2))
  simp only [mean,uniform,Fintype.card_fin]
  refine (finProdFinEquiv.symm.sum_comp g).trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  refine Eq.trans ?_ ((Fintype.equivFin A).symm.sum_comp
    (fun j => (1/(d:ℝ))*(1/(Fintype.card A:ℝ)*f (v (e i,j)))))
  apply Finset.sum_congr rfl
  intro j _
  simp only [g,Nat.cast_mul,one_div,mul_inv,mul_assoc]

private def targetRule (room : k≤l) (v : Cube k) : Rule k l where
  names j := if h : j.val < k then some ⟨j,h⟩ else none
  test p w := p v && decide (v=fun i => w (i.castLE room))

private def literalRule (room : k≤l) (i : Fin k) (v : Cube k) : Rule k l where
  names := (targetRule room v).names
  test _ w := decide (w (i.castLE room)=v i)

private theorem padded {T : Test b} (room : T.arity≤l) (s : Fin T.seeds) (v : Cube T.arity)
    (w : Lax641446.RoundedScores.Assignment b) (j : Fin T.arity) :
    restrictBits (((targetRule room v).apply (raw T s)).names) w (j.castLE room) =
      w (T.query s j) := by
  simp [restrictBits,Rule.apply,targetRule,raw,j.isLt]

private theorem read_pair {T : Test b} (room : T.arity≤l) (s : Fin T.seeds)
    (v : Cube T.arity) (i : Fin T.arity) :
    ((((targetRule room v).apply (raw T s)).eval),(((literalRule room i v).apply (raw T s)).eval)) =
      (T.event s v,literal (T.query s i) (v i)) := by
  apply Prod.ext
  · funext w
    change (T.passes s v && decide (v=fun j =>
      restrictBits ((targetRule room v).apply (raw T s)).names w (j.castLE room))) = T.event s v w
    simp only [padded,Test.event]
    rfl
  · funext w
    change decide (restrictBits ((targetRule room v).apply (raw T s)).names w (i.castLE room) = v i) = _
    rw [padded]
    rfl

/--
---
conclusion: Lax641446.TargetWriters.ordinary
---
Attach one uniform target answer vector to the sampled test. The
first endpoint checks acceptance and equality with the entire target.
The second checks just one selected bit against that same target.
Map the joint sample to its predicates, retaining rejected targets
and allowing repeated query positions.
-/
theorem ordinary (D : Draws k) (room : k≤l) (i : Fin k) :
    ∃ P Q : Draws l, ∀ {b : ℕ} (T : Test b) (x : BitString), Sampled D x T →
      ∃ (ar : T.arity=k) (d : ℕ) (hd : 0<d) (u v : Fin d → Program b l),
        Reads P x u ∧ Reads Q x v ∧
        pairLaw hd u v = mapLaw (ordinaryDraw T)
          (fun z => (T.event z.1 z.2,literal (T.query z.1 (i.cast ar.symm)) (z.2 (i.cast ar.symm)))) := by
  obtain ⟨P,first⟩ := Lax641446.TargetWriters.transform D (targetRule room)
  obtain ⟨Q,second⟩ := Lax641446.TargetWriters.transform D (literalRule room i)
  refine ⟨P,Q,?_⟩
  rintro b T x ⟨ar,d,hd,e,h,read⟩
  subst k
  have pos := Nat.mul_pos hd (Fintype.card_pos (α:=Cube T.arity))
  refine ⟨rfl,_,pos,_,_,first _ _ read,second _ _ read,?_⟩
  unfold ordinaryDraw
  rw [←h,←uniform_joint hd e]
  apply congrArg (mapLaw _)
  funext s
  exact read_pair room _ _ i

end
end Lax641446Proofs.TargetWriters
