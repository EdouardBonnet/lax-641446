import Lax641446.FieldLoops
import Lax641446Proofs.MatrixEncoding
import Lax641446Proofs.FormulaNameWriters
import Lax323828Proofs.PCPFoundation.Classes.P.BoundedQuant

namespace Lax641446Proofs.FieldLoops
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TableWriters Lax641446.FieldLoops
open Lax641446Proofs.MatrixEncoding
open Lax641446Proofs.TowerParameterWriters (payload payload_fp payload_block)
open Lax641446Proofs.FormulaNameWriters (pop pop_fp pop_block)
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical

variable {A B C : Type} {K : Type} [Field K] [Fintype K] {q : ℕ}

def Fast (f : BitString → A) := ∀ v, FPPred fun z => f z=v

theorem Fast.const (x : A) : Fast fun _ => x := fun a => FPPred.const (x=a)

theorem Fast.congr {f g : BitString → A} (hf : Fast f) (h : ∀ z, f z=g z) : Fast g :=
  fun v => (hf v).of_iff (fun z => by rw [h])

theorem Fast.ite {f g : BitString → A} {p : BitString → Prop} [DecidablePred p]
    (hp : FPPred p) (hf : Fast f) (hg : Fast g) : Fast fun z => if p z then f z else g z := by
  intro v
  apply ((hp.and (hf v)).or (hp.not.and (hg v))).of_iff
  intro z
  dsimp only
  split <;> tauto

theorem exists_fin {p : A → BitString → Prop} (s : Finset A) (h : ∀ i, FPPred (p i)) :
    FPPred (fun z => ∃ i ∈ s, p i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using FPPred.const False
  | @insert a s ha ih =>
    apply ((h a).or ih).of_iff
    intro z
    simp

theorem Fast.bin [Fintype A] [Fintype B] (op : A → B → C)
    {f : BitString → A} {g : BitString → B} (hf : Fast f) (hg : Fast g) :
    Fast fun z => op (f z) (g z) := by
  intro c
  have h (p : A × B) := ((hf p.1).and (hg p.2)).and (FPPred.const (op p.1 p.2=c))
  apply (exists_fin Finset.univ h).of_iff
  intro z
  simp

theorem Fast.bounded {f : BitString → ℕ} (hf : UnaryFn f) (m : ℕ) (le : ∀ z, f z<m)
    (a : ℕ → A) : Fast fun z => a (f z) := by
  intro v
  have h (i : ℕ) := (FPPred.eq hf (UnaryFn.const i)).and (FPPred.const (a i=v))
  apply (exists_fin (Finset.range m) h).of_iff
  intro z
  simp [le z]

omit [Field K] in
theorem Fast.write (e : K ≃ Fin q) {f : BitString → K} (hf : Fast f) :
    Polytime id (code e) f := by
  have partialSum (s : Finset K) :
      UnaryFn (fun z => ∑ v ∈ s, if f z=v then (e v).val else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using UnaryFn.const 0
    | @insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      exact (UnaryFn.ite (hf v) (UnaryFn.const _) (UnaryFn.const 0)).add ih
  have h : UnaryFn fun z => (e (f z)).val :=
    (partialSum Finset.univ).of_eq fun z => by simp
  exact realize _ _ _ _ h.mem_FP (fun _ => rfl)

omit [Fintype K] in
theorem additions [CharP K 2] (v : K) {n : BitString → ℕ} (hn : UnaryFn n) :
    Fast fun z => n z • v := by
  apply (Fast.bounded (hn.mod (UnaryFn.const 2)) 2 (fun _ => Nat.mod_lt _ (by decide))
    (fun m => (m:K)*v)).congr
  intro z
  rw [nsmul_eq_mul,←CharP.cast_eq_mod K 2]

theorem powers (v : K) {n : BitString → ℕ} (hn : UnaryFn n) : Fast fun z => v^(n z) := by
  by_cases hv : v=0
  · apply (Fast.ite (FPPred.eq hn (UnaryFn.const 0)) (Fast.const (1:K)) (Fast.const 0)).congr
    intro z
    split
    next h => rw [h,pow_zero]
    next h => rw [hv,zero_pow h]
  let m := Fintype.card K-1
  have pos : 0<m := Nat.sub_pos_of_lt Fintype.one_lt_card
  apply (Fast.bounded (hn.mod (UnaryFn.const m)) m (fun _ => Nat.mod_lt _ pos) (fun i => v^i)).congr
  intro z
  have one : v^m=1 := FiniteField.pow_card_sub_one_eq_one v hv
  calc
    v^(n z%m) = v^(n z%m + m*(n z/m)) := by rw [pow_add,pow_mul,one,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

variable {n : BitString → ℕ} {f : BitString → ℕ → K}

noncomputable def freq (n : BitString → ℕ) (f : BitString → ℕ → K) (v : K) (z : BitString) :=
  ((Finset.range (n z)).filter fun i => f z i = v).card

omit [Field K] [Fintype K] in
theorem freq_fp (hn : UnaryFn n) (hf : Fast fun w => f (pairFst w) (pairSnd w).length)
    (v : K) : UnaryFn (freq n f v) := by
  apply (hn.count (hf v)).of_eq
  intro z
  simp only [freq,pairFst_pair,pairSnd_pair,List.length_replicate]

private theorem sum_by_frequency [CharP K 2] (hn : UnaryFn n) (hf : Fast fun w => f (pairFst w) (pairSnd w).length) :
    Fast fun z => ∑ i ∈ Finset.range (n z), f z i := by
  have part (s : Finset K) : Fast fun z => ∑ v ∈ s, freq n f v z • v := by
    induction s using Finset.induction_on with
    | empty => simpa using Fast.const (0:K)
    | @insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      exact Fast.bin (·+·) (additions v (freq_fp hn hf v)) ih
  apply (part Finset.univ).congr
  intro z
  rw [←Finset.sum_fiberwise _ (f z) (f z)]
  apply Finset.sum_congr rfl
  intro v _
  unfold freq
  rw [←Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.symm

theorem products (hn : UnaryFn n) (hf : Fast fun w => f (pairFst w) (pairSnd w).length) :
    Fast fun z => ∏ i ∈ Finset.range (n z), f z i := by
  have part (s : Finset K) : Fast fun z => ∏ v ∈ s, v^(freq n f v z) := by
    induction s using Finset.induction_on with
    | empty => simpa using Fast.const (1:K)
    | @insert v s hv ih =>
      simp only [Finset.prod_insert hv]
      exact Fast.bin (·*·) (powers v (freq_fp hn hf v)) ih
  apply (part Finset.univ).congr
  intro z
  rw [←Finset.prod_fiberwise _ (f z) (f z)]
  apply Finset.prod_congr rfl
  intro v _
  unfold freq
  rw [←Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.symm

omit [Field K] [Fintype K] in
theorem reader (e : K ≃ Fin q) (body : Polytime oneIndex (code e) (fun p => f p.1 p.2)) :
    Fast fun w => f (pairFst w) (pairSnd w).length := by
  obtain ⟨g,hg,eq⟩ := extend body
  have num : Polytime indexed unary (fun p => (e (f p.1 p.2)).val) :=
    realize _ _ _ g hg (fun p => eq p)
  have h := call1 num Cobham.fstBlock_mem_FP UnaryFn.index
  intro v
  exact (FPPred.eq h (UnaryFn.const (e v).val)).of_iff fun _ => by simp [Fin.val_inj]

/--
---
conclusion: Lax641446.FieldLoops.loops
---
For each possible value count the indices returning that value.
The sum uses the parity of each count. For nonzero values the
product uses the count modulo the order of the unit group, and
a zero value kills the product exactly when its count is positive.
-/
theorem loops [CharP K 2] (e : K ≃ Fin q) (n : BitString → ℕ) (f : BitString → ℕ → K)
    (length : Polytime id unary n) (body : Polytime oneIndex (code e) (fun p => f p.1 p.2)) :
    Polytime id (code e) (fun z => ∑ i ∈ Finset.range (n z), f z i) ∧
    Polytime id (code e) (fun z => ∏ i ∈ Finset.range (n z), f z i) := by
  have h := unary_of_machine length
  have b := reader e body
  exact ⟨(sum_by_frequency h b).write e,(products h b).write e⟩

/-- Use the bounded-loop machine with the enumeration of the fixed field.
Reading the unary output gives the equality predicates used by the pencil algorithms. -/
theorem sums [CharP K 2] (hn : UnaryFn n) (hf : Fast fun w => f (pairFst w) (pairSnd w).length) :
    Fast fun z => ∑ i ∈ Finset.range (n z), f z i := by
  let e := Fintype.equivFin K
  have body : Polytime oneIndex (code e) (fun p => f p.1 p.2) := by
    obtain ⟨g,hg,eq⟩ := extend (hf.write e)
    refine realize _ _ _ _ (mem_FP_comp (mem_FP_pair payload_fp pop_fp) hg) fun p => ?_
    simp only [Function.comp_apply,oneIndex,encodePair,payload_block,pop_block]
    simpa only [id_eq,pairFst_pair,pairSnd_pair,unary,List.length_replicate] using
      eq (pair p.1 (unary p.2))
  have sum := (Lax641446.FieldLoops.loops e n f (machine_of_unary hn) body).1
  obtain ⟨g,hg,eq⟩ := extend sum
  have num : UnaryFn fun z => (e (∑ i ∈ Finset.range (n z), f z i)).val :=
    unary_of_machine (realize _ _ _ g hg (fun z => eq z))
  intro v
  exact (FPPred.eq num (UnaryFn.const (e v).val)).of_iff fun _ => by simp [Fin.val_inj]

end Lax641446Proofs.FieldLoops
