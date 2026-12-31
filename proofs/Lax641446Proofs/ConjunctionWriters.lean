import Lax641446.ConjunctionWriters
import Lax641446Proofs.PrimitiveWriters

namespace Lax641446Proofs.ConjunctionWriters
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.DemandWriters
open Lax641446.ExteriorSelection Lax641446.PrefixLaws
open Lax641446.TargetWriters Lax641446.DemandTemplate Lax641446.QuestionWriters
open Lax641446.EntropyRounding Lax641446.ConjunctionWriters
open Lax641446.FourCalibration (uniform joint)
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax641446.TableWriters Lax641446.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n k l b d e : ℕ}

private def both (p : Cube k → Bool) (q : Cube l → Bool) (w : Cube (k+l)) :=
  p (fun i => w (i.castAdd l)) && q (fun i => w (i.natAdd k))

private def table (k l u v : ℕ) :=
  ∑ p : Cube k → Bool, if u=code p then
    ∑ q : Cube l → Bool, if v=code q then code (both p q) else 0
  else 0

private theorem both_fp {u v : BitString → ℕ} (hu : UnaryFn u) (hv : UnaryFn v) :
    UnaryFn (fun x => table k l (u x) (v x)) :=
  finite_sum _ _ fun _ => UnaryFn.ite (FPPred.eq hu (UnaryFn.const _))
    (finite_sum _ _ fun _ => UnaryFn.ite (FPPred.eq hv (UnaryFn.const _))
      (UnaryFn.const _) (UnaryFn.const 0)) (UnaryFn.const 0)

/--
---
conclusion: Lax641446.ConjunctionWriters.concatenate
---
Split the seed using the second count. Append the query names in
their original order and read the conjunction table from the two
fixed-size truth tables.
-/
theorem concatenate (D : Draws k) (E : Draws l) :
    ∃ P : Draws (k+l), ∀ {b d e : ℕ} (u : Fin d → Program b k) (v : Fin e → Program b l)
      (x : BitString), Reads D x u → Reads E x v → Reads P x (draw u v) := by
  let P : Draws (k+l) := {
    bits := D.bits
    count := fun x => D.count x * E.count x
    query := fun x s => Fin.append (D.query x (s/E.count x)) (E.query x (s%E.count x))
    test := fun x s => table k l (D.test x (s/E.count x)) (E.test x (s%E.count x))
    bits_time := D.bits_time
    count_time := machine_of_unary ((unary_of_machine D.count_time).mul (unary_of_machine E.count_time))
    query_time := by
      intro i
      apply indexed_one
      intro x s hx hs
      have hn := (unary_of_machine E.count_time).comp hx
      cases i using Fin.addCases with
      | left j => simp only [Fin.append_left]; exact call1 (D.query_time j) hx (hs.div hn)
      | right j => simp only [Fin.append_right]; exact call1 (E.query_time j) hx (hs.mod hn)
    test_time := by
      apply indexed_one
      intro x s hx hs
      have hn := (unary_of_machine E.count_time).comp hx
      exact both_fp (call1 D.test_time hx (hs.div hn)) (call1 E.test_time hx (hs.mod hn)) }
  refine ⟨P,?_⟩
  intro b d e u v x hu hv
  refine ⟨hu.bits,congrArg₂ (· * ·) hu.count hv.count,?_,?_⟩
  · intro s i
    let p : Fin d × Fin e := finProdFinEquiv.symm s
    change Fin.append (D.query x (s.val/E.count x)) (E.query x (s.val%E.count x)) i = _
    rw [hv.count]
    change Fin.append (D.query x p.1) (E.query x p.2) i =
      Lax641446.KeyWriters.name (Fin.append (u p.1).names (v p.2).names i)
    cases i using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact hu.query p.1 j
    | right j => simp only [Fin.append_right]; exact hv.query p.2 j
  · intro s
    let p : Fin d × Fin e := finProdFinEquiv.symm s
    change table k l (D.test x (s.val/E.count x)) (E.test x (s.val%E.count x)) = _
    rw [hv.count]
    change table k l (D.test x p.1) (E.test x p.2) = code (both (u p.1).test (v p.2).test)
    rw [hu.test,hv.test]
    simp [table,code,Fin.val_inj]

private theorem run (u : Fin d → Program b k) (v : Fin e → Program b l) (s : Fin (d*e)) :
    (draw u v s).eval = meet (u (finProdFinEquiv.symm s).1).eval (v (finProdFinEquiv.symm s).2).eval := by
  funext w
  simp [draw,join,Program.eval,meet,restrictBits]
  rfl

private theorem split (hd : 0<d) (he : 0<e) (f : Fin d → Fin e → ℝ) :
    mean (uniform (Fin (d*e)) ⟨⟨0,Nat.mul_pos hd he⟩⟩) (fun s =>
      f (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) =
    mean (uniform (Fin d) ⟨⟨0,hd⟩⟩) (fun i => mean (uniform (Fin e) ⟨⟨0,he⟩⟩) (f i)) := by
  let g (p : Fin d × Fin e) := 1/(↑(d*e):ℝ)*f p.1 p.2
  simp only [mean,uniform,Fintype.card_fin]
  refine (finProdFinEquiv.symm.sum_comp g).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [g,Nat.cast_mul,one_div,mul_inv,mul_assoc,Finset.mul_sum]

private theorem empty (F : Draws 4) :
    ∃ P : Draws 0, ∀ {b : ℕ} (L : Fin 0 → Law (Predicate b)) (x : BitString),
      F.bits x=b → Single P x (mapLaw (sampled L) conjunction) := by
  let P : Draws 0 := {
    bits := F.bits
    count := fun _ => 1
    query := fun _ _ _ => 0
    test := fun _ _ => code (fun _ : Cube 0 => true)
    bits_time := F.bits_time
    count_time := machine_of_unary (UnaryFn.const 1)
    query_time := fun i => Fin.elim0 i
    test_time := by apply indexed_one; intros; exact UnaryFn.const _ }
  refine ⟨P,?_⟩
  intro b L x hx
  refine ⟨1,by decide,fun _ => Lax641446.PrimitivePrograms.constP b 0 true,
    ⟨hx,rfl,fun _ i => Fin.elim0 i,fun _ => rfl⟩,law_eq _ _ (fun f => ?_)⟩
  simp only [predicateLaw,mean_map,conjunction_empty]
  simp only [mean,← Finset.sum_mul,Law.total]
  rfl

/--
---
conclusion: Lax641446.ConjunctionWriters.conjunctions
---
The empty list evaluates to true. Prepend one independent draw
at each step, splitting the mean over the two seed digits. This
gives the product of the specified laws even with different counts.
-/
theorem conjunctions (F : Draws 4) (D : Fin n → Draws k) :
    ∃ P : Draws (n*k), ∀ {b : ℕ} (L : Fin n → Law (Predicate b)) (x : BitString),
      F.bits x=b → (∀ i, Single (D i) x (L i)) → Single P x (mapLaw (sampled L) conjunction) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    obtain ⟨P,h⟩ := empty F
    exact ⟨P,fun L x hx _ => h L x hx⟩
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    obtain ⟨P,h⟩ := ih (fun i => D i.succ)
    obtain ⟨Q,r⟩ := Lax641446.ConjunctionWriters.concatenate (D 0) P
    refine ⟨Q,?_⟩
    intro b L x hx inp
    obtain ⟨d,hd,u,hu,eq⟩ := inp 0
    obtain ⟨e,he,v,hv,eqv⟩ := h (fun i => L i.succ) x hx (fun i => inp i.succ)
    refine ⟨_,Nat.mul_pos hd he,_,r _ _ x hu hv,law_eq _ _ (fun f => ?_)⟩
    rw [mean_map _ conjunction,mean_cons,←eq]
    simp only [conjunction_cons]
    have aux (a : Predicate b) :
        mean (sampled (fun i => L i.succ)) (fun z => f (meet a (conjunction z))) =
        mean (predicateLaw he v) (fun y => f (meet a y)) := by rw [eqv,mean_map]
    simp only [aux,predicateLaw,mean_map,run]
    exact split hd he (fun i j => f (meet (u i).eval (v j).eval))

/--
---
conclusion: Lax641446.ConjunctionWriters.ordered
---
Read both members of the initial comparison from the same first
digit. Use a single second digit for all remaining factors on both
sides. The resulting joint law retains every shared draw.
-/
theorem ordered (F : Draws 4) (P Q : Draws k) (D : Fin n → Draws k) :
    ∃ U V : Draws ((n+1)*k), ∀ {b : ℕ} (A : Law (Predicate b × Predicate b))
      (L : Fin n → Law (Predicate b)) (x : BitString), F.bits x=b → Joint P Q x A →
      (∀ i, Single (D i) x (L i)) →
      Joint U V x (mapLaw (joint A (sampled L))
        (fun z => (conjunction (Fin.cons z.1.1 z.2),conjunction (Fin.cons z.1.2 z.2)))) := by
  rw [Nat.succ_mul,Nat.add_comm]
  obtain ⟨T,h⟩ := Lax641446.ConjunctionWriters.conjunctions F D
  obtain ⟨U,lread⟩ := Lax641446.ConjunctionWriters.concatenate P T
  obtain ⟨V,rread⟩ := Lax641446.ConjunctionWriters.concatenate Q T
  refine ⟨U,V,?_⟩
  rintro b A L x hx ⟨d,hd,u,v,hu,hv,rfl⟩ inp
  obtain ⟨e,he,w,hw,eq⟩ := h L x hx inp
  refine ⟨_,Nat.mul_pos hd he,_,_,lread _ _ x hu hw,rread _ _ x hv hw,law_eq _ _ (fun f => ?_)⟩
  have aux (p : Predicate b × Predicate b) :
      mean (sampled L) (fun z => f (meet p.1 (conjunction z),meet p.2 (conjunction z))) =
      mean (predicateLaw he w) (fun y => f (meet p.1 y,meet p.2 y)) := by rw [eq,mean_map]
  simp only [mean_map,mean_joint,conjunction_cons,aux]
  simp only [pairLaw,predicateLaw,mean_map,run]
  exact split hd he (fun i j => f (meet (u i).eval (w j).eval,meet (v i).eval (w j).eval))

end
end Lax641446Proofs.ConjunctionWriters
