import Lax641446.MatrixIteration
import Lax641446Proofs.MatrixTape
import Lax641446Proofs.ImageNumbering

namespace Lax641446Proofs.MatrixIteration
open Lax641446.MatrixIteration Lax641446.SpanWriters Lax641446.GapReduction
open Lax641446.MatrixEncoding Lax641446.MatrixTape
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.TowerParameterWriters
open Lax641446Proofs.FormulaNameWriters Lax641446Proofs.ImageNumbering
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
variable {K : Type} [Field K] [Fintype K] {q : ℕ}

def state (e : Fin q ≃ K) (n m : BitString → ℕ) (z : BitString) (t : ℕ) (A : Grid K) :=
  encodePair (z,encodePair (unary t,pack e (n z) (m z) A))

def counter (w : BitString) := (payload (pop w)).length

def data (e : Fin q ≃ K) (m : BitString → ℕ) (w : BitString) :=
  Lax641446.MatrixTape.get e (m (payload w)) (pop (pop w))

def advance (e : Fin q ≃ K) (n m : BitString → ℕ) (step : Step K) (w : BitString) :=
  state e n m (payload w) (counter w+1) (step (payload w) (counter w) (data e m w))

omit [Field K] [Fintype K] in
theorem same_pack (e : Fin q ≃ K) (a b : ℕ) (A B : Grid K) (h : agree a b A B) :
    pack e a b A=pack e a b B := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have hq : 0<q := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at lt
  have hb : 0<b := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at lt
  have row : i/q/b < a := (Nat.div_lt_iff_lt_mul hb).mpr ((Nat.div_lt_iff_lt_mul hq).mpr lt)
  simp only [h _ row _ (Nat.mod_lt _ hb)]

theorem recover (e : Fin q ≃ K) (n m : BitString → ℕ) (z : BitString) (t : ℕ) (A : Grid K) :
    agree (n z) (m z) (data e m (state e n m z t A)) A := by
  simp only [state,data,encodePair,pop_block,payload_block]
  exact (Lax641446.MatrixTape.exact_entry e _ _ _).2

theorem invariant (e : Fin q ≃ K) (n m : BitString → ℕ) (init : Table K) (step : Step K)
    (locality : ∀ z t A B, agree (n z) (m z) A B → agree (n z) (m z) (step z t A) (step z t B))
    (z : BitString) (t : ℕ) :
    (advance e n m step)^[t] (state e n m z 0 (init z)) =
      state e n m z t (applySteps init step z t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,advance]
    let A := applySteps init step z t
    have src : payload (state e n m z t A)=z := payload_block _ _
    have c : counter (state e n m z t A)=t := by
      simp [counter,state,encodePair,payload_block,unary]
    rw [src,c,applySteps]
    have next := locality z t _ _ (recover e n m z t A)
    exact congrArg (fun x => encodePair (z,encodePair (unary (t+1),x))) (same_pack e _ _ _ _ next)

omit [Field K] in
theorem state_fp (e : Fin q ≃ K) {n m : BitString → ℕ} (hn : UnaryFn n) (hm : UnaryFn m)
    {u : BitString → BitString} (hu : u∈FP) {t : BitString → ℕ} (ht : UnaryFn t)
    {A : Table K} (hA : Reads e A) : (fun z => state e n m (u z) (t z) (A z))∈FP :=
  makePair hu (makePair ht.mem_FP (MatrixTape.store_fp e (hn.comp hu) (hm.comp hu)
    (SpanWriters.access hA)))

theorem data_fp (e : Fin q ≃ K) {m : BitString → ℕ} (hm : UnaryFn m)
    {u : BitString → BitString} (hu : u∈FP) : Reads e (fun z => data e m (u z)) :=
  MatrixTape.toReads e (MatrixTape.retrieve_fp e (hm.comp (mem_FP_comp hu payload_fp))
    (mem_FP_comp (mem_FP_comp hu pop_fp) pop_fp))

def budget (q : ℕ) (n m : BitString → ℕ) (z : BitString) (t : ℕ) :=
  z.length+z.length+1+(t+t+1+n z*m z*q)

omit [Field K] [Fintype K] in
theorem length (e : Fin q ≃ K) (n m : BitString → ℕ) (z : BitString) (t : ℕ) (A : Grid K) :
    (state e n m z t A).length=budget q n m z t := by
  simp [state,encodePair,block,pack,unary,budget]
  omega

/--
---
conclusion: Lax641446.MatrixIteration.run
---
The state stores the source tape, counter and packed array. Reading
and rewriting the rectangle preserves all its entries. Locality
ensures that each subsequent packed state is the one obtained from
the mathematical update. Only the counter grows across iterations.
-/
theorem run {K : Type} [Field K] [Fintype K] {q : ℕ} (e : Fin q ≃ K)
    (n m k : BitString → ℕ) (init : Table K) (step : Step K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (hk : Polytime id unary k)
    (first : Reads e init)
    (locality : ∀ z t A B, agree (n z) (m z) A B → agree (n z) (m z) (step z t A) (step z t B))
    (next : ∀ (u : BitString → BitString) (i : BitString → ℕ) (A : Table K),
      Polytime id id u → Polytime id unary i → Reads e A → Reads e (fun z => step (u z) (i z) (A z))) :
    ∃ B : Table K, Reads e B ∧ ∀ z, agree (n z) (m z) (B z) (applySteps init step z (k z)) := by
  have N := unary_of_machine hn
  have M := unary_of_machine hm
  have T := unary_of_machine hk
  have C : UnaryFn counter := UnaryFn.length (mem_FP_comp pop_fp payload_fp)
  have initial := state_fp e N M id_mem_FP (UnaryFn.const 0) first
  have update := next payload counter (data e m) (realize _ _ _ _ payload_fp (fun _ => rfl))
    (machine_of_unary C) (data_fp e M id_mem_FP)
  have inc : advance e n m step ∈ FP := state_fp e N M payload_fp (C.add (UnaryFn.const 1)) update
  have L : UnaryFn List.length := unaryLength_mem_FP
  have B : UnaryFn (fun z => budget q n m z (k z)) :=
    ((L.add L).add (UnaryFn.const 1)).add (((T.add T).add (UnaryFn.const 1)).add
      ((N.mul M).mul (UnaryFn.const q)))
  have result := iterate_mem_FP inc initial T.mem_FP B.mem_FP (fun z i hi => by
    simp only [id_eq,List.length_replicate,invariant e n m init step locality,length,budget] at hi ⊢
    omega)
  simp only [id_eq,List.length_replicate,invariant e n m init step locality] at result
  exact ⟨_,data_fp e M result,fun z => recover e n m z _ _⟩

end Lax641446Proofs.MatrixIteration
