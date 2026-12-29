import Lax641446.ResamplingWriters
import Lax641446Proofs.ComparisonWriters
import Lax641446Proofs.ResamplingTemplate

namespace Lax641446Proofs.ResamplingWriters
open Lax641446.KeyWriters Lax641446.GapReduction Lax641446.ScoreCells
open Lax641446.DemandWriters Lax641446.ComparisonWriters Lax641446.ResamplingTemplate
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k a R m h b d n : ℕ}

private def blockAt (h d s j : ℕ) := s/(h*(d*d))^j % (h*(d*d))
private def flag (h d s j : ℕ) := blockAt h d s j / (d*d)
private def selected (h d s j : ℕ) (side : Bool) :=
  let ab := blockAt h d s j % (d*d)
  if side = true ∧ flag h d s j = 0 then ab % d else ab/d

private theorem flag_eq (s : Fin (Fintype.card (Draw h d n))) (i : Fin n) :
    flag h d s i = (decode h d n s i).1.val := rfl

private theorem selected_eq (s : Fin (Fintype.card (Draw h d n))) (i : Fin n) (side : Bool) :
    selected h d s i side = (chosen (decode h d n s) side i).val := by
  simp only [selected,chosen,keep,flag_eq,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_not]
  split <;> rfl

private def mark (D : Draws k) (h n : ℕ) (x : BitString) (s : ℕ) :=
  ∑ p : Pattern k n, if
    (∀ i : Fin n, (flag h (D.count x) s i = 0 ↔ p.1 i = false)) ∧
    (∀ side (i : Fin n), D.test x (selected h (D.count x) s i side) = code (p.2 side i))
    then (Fintype.equivFin _ p).val else 0

private def position (D : Draws k) (h n : ℕ) (x : BitString) (s : ℕ) (side : Bool) (i : Fin a) :=
  if hi : i.val < n*k then
    let p := finProdFinEquiv.symm (⟨i.val,hi⟩ : Fin (n*k))
    D.query x (selected h (D.count x) s p.1 side) p.2
  else 0

private theorem mark_eq (D : Draws k) (x : BitString) (draw : Fin d → Program b k)
    (read : Lax641446.DemandWriters.Reads D x draw) (s : Fin (Fintype.card (Draw h d n))) :
    mark D h n x s = (Fintype.equivFin (Pattern k n) (keep (decode h d n s),
      fun side i => (draw (chosen (decode h d n s) side i)).test)).val := by
  let v := decode h d n s
  let r : Pattern k n := (keep v,fun side i => (draw (chosen v side i)).test)
  have mask (i : Fin n) (p : Pattern k n) :
      ((v i).1.val = 0 ↔ p.1 i = false) ↔ r.1 i = p.1 i := by
    cases e : p.1 i <;> simp [r,keep]
  have eq (p : Pattern k n) : ((∀ i : Fin n, ((v i).1.val = 0 ↔ p.1 i = false)) ∧
      (∀ side i, code (r.2 side i) = code (p.2 side i))) ↔ r=p := by
    simp only [mask,code,Fin.val_inj,Equiv.apply_eq_iff_eq,Prod.ext_iff,funext_iff]
  unfold mark
  simp only [read.count,flag_eq,selected_eq,read.test]
  change (∑ p : Pattern k n, if (∀ i : Fin n, ((v i).1.val = 0 ↔ p.1 i = false)) ∧
      (∀ side i, code (r.2 side i) = code (p.2 side i)) then (Fintype.equivFin _ p).val else 0) = _
  simp only [eq,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

variable {x : BitString → BitString} {s : BitString → ℕ}
private theorem block_fp (D : Draws k) (h j : ℕ) (hx : x∈FP) (hs : UnaryFn s) :
    UnaryFn (fun z => blockAt h (D.count (x z)) (s z) j) := by
  have d := (unary_of_machine D.count_time).comp hx
  have base := (UnaryFn.const h).mul (d.mul d)
  exact (hs.div (power base j)).mod base

private theorem flag_fp (D : Draws k) (h j : ℕ) (hx : x∈FP) (hs : UnaryFn s) :
    UnaryFn (fun z => flag h (D.count (x z)) (s z) j) := by
  have d := (unary_of_machine D.count_time).comp hx
  exact (block_fp D h j hx hs).div (d.mul d)

private theorem selected_fp (D : Draws k) (h j : ℕ) (side : Bool) (hx : x∈FP) (hs : UnaryFn s) :
    UnaryFn (fun z => selected h (D.count (x z)) (s z) j side) := by
  have d := (unary_of_machine D.count_time).comp hx
  have ab := (block_fp D h j hx hs).mod (d.mul d)
  exact UnaryFn.ite ((FPPred.const (side=true)).and (FPPred.eq (flag_fp D h j hx hs) (UnaryFn.const 0)))
    (ab.mod d) (ab.div d)

private theorem mark_fp (D : Draws k) (h n : ℕ) (hx : x∈FP) (hs : UnaryFn s) :
    UnaryFn (fun z => mark D h n (x z) (s z)) := by
  unfold mark
  apply finite_sum
  intro p
  apply UnaryFn.ite _ (UnaryFn.const _) (UnaryFn.const _)
  apply FPPred.and
  · apply finite_all
    intro i
    have test := FPPred.eq (flag_fp D h i hx hs) (UnaryFn.const 0)
    cases e : p.1 i
    · exact test.of_iff fun _ => by simp
    · exact test.not.of_iff fun _ => by simp
  · exact finite_all fun side => finite_all fun i => FPPred.eq
      (call1 D.test_time hx (selected_fp D h i side hx hs)) (UnaryFn.const _)

private theorem position_fp (D : Draws k) (h n : ℕ) (side : Bool) (i : Fin a)
    (hx : x∈FP) (hs : UnaryFn s) : UnaryFn (fun z => position D h n (x z) (s z) side i) := by
  by_cases hi : i.val<n*k
  · simp only [position,dif_pos hi]
    let p := finProdFinEquiv.symm (⟨i.val,hi⟩ : Fin (n*k))
    exact call1 (D.query_time p.2) hx (selected_fp D h p.1 side hx hs)
  · simp only [position,dif_neg hi]
    exact UnaryFn.const 0

/--
---
conclusion: Lax641446.ResamplingWriters.sampler
---
Write the seed in base $h d^2$ for $h$ possible flags and $d$
public draws. Division by $d^2$ reads the flag and the remaining
digits give the two programs. Scan the fixed pattern list to identify
the mask and the selected Boolean tables. The conditional masses are
independent of the formula since only this pattern, the scale list
and the fixed numerical weight enter the two amplitude scores.
-/
theorem sampler (D : Draws k) (ss : List ℝ) (B : Reader a (2*R*m+1)) (hm : 0<m)
    (hh : 0<h) (fit : ss.length*k≤a) (W : ℕ) :
    ∃ S : Samples a R m, ∀ {b d : ℕ} (hd : 0<d) (draw : Fin d → Program b k) (x : BitString),
      Lax641446.DemandWriters.Reads D x draw →
      Lax641446.ComparisonWriters.Reads S x (scheme (coding B hm b) ss hh hd draw fit W) := by
  let U₀ := scheme (coding B hm 0) ss hh Nat.zero_lt_one (fun _ => blank 0 k) fit W
  let count (x : BitString) := (h*(D.count x*D.count x))^ss.length
  have run := unary_of_machine D.count_time
  have time : Polytime id Lax641446.MatrixEncoding.unary count :=
    machine_of_unary (power ((UnaryFn.const h).mul (run.mul run)) ss.length)
  let S : Samples a R m :=
    ⟨count,count,fun _ _ => 1,mark D h ss.length,position D h ss.length,
     U₀.patterns,massAt R m U₀,time,time,indexed_one (fun _ _ => UnaryFn.const 1),
     indexed_one (mark_fp D h ss.length),fun side i => indexed_one (position_fp D h ss.length side i)⟩
  refine ⟨S,?_⟩
  intro b d hd draw x read
  let U := scheme (coding B hm b) ss hh hd draw fit W
  have size : count x=Fintype.card (Draw h d ss.length) := by simp [count,Draw,Atom,read.count]
  refine ⟨size,?_,?_,?_,?_⟩
  · change 0 < count x
    dsimp [count]
    rw [read.count]
    positivity
  · intro s
    change (1:ℚ)/_ = (↑(1:ℕ):ℚ)/↑(count x)
    rw [size,Nat.cast_one]
  · intro s side i
    change position D h ss.length x s side i =
      name (Lax641446.DemandTemplate.names (a:=a) draw (chosen (decode h d ss.length s) side) i)
    unfold position Lax641446.DemandTemplate.names
    split
    · simp only [read.count,selected_eq,read.query]
    · rw [name,←finSuccEquiv_zero,Equiv.symm_apply_apply]; rfl
  · intro s
    exact ⟨U.pattern s,mark_eq D x draw read s,fun _ => rfl⟩

end
end Lax641446Proofs.ResamplingWriters
