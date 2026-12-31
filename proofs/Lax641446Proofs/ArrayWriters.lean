import Lax641446.ArrayWriters
import Lax641446Proofs.MatrixIteration

namespace Lax641446Proofs.ArrayWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.MatrixIteration
open Lax641446.MatrixTape Lax641446.SpanWriters Lax641446.ArrayWriters
open Lax641446Proofs.MatrixIteration Lax641446Proofs.MatrixEncoding
open Lax641446Proofs.TowerParameterWriters Lax641446Proofs.FormulaNameWriters
open Lax641446Proofs.FieldLoops Lax641446Proofs.SpanWriters
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical

variable {α β γ K L G : Type} {q : ℕ} {c : α → BitString} {d : β → BitString} {b : γ → BitString}
variable {f : β → α} {g : γ → β} {n m k : α → ℕ}

def Along (d : β → BitString) (c : α → BitString) (f : β → α) :=
  ∃ u : BitString → BitString, u∈FP ∧ ∀ x, u (d x) = c (f x)

def Small (c : α → BitString) (n : α → ℕ) :=
  ∃ u : BitString → ℕ, UnaryFn u ∧ ∀ x, u (c x)=n x

def Test (c : α → BitString) (p : α → Prop) :=
  ∃ u : BitString → Prop, FPPred u ∧ ∀ x, u (c x) ↔ p x

def Item (c : α → BitString) (a : α → K) :=
  ∃ u : BitString → K, Fast u ∧ ∀ x, u (c x)=a x

theorem Along.refl (c : α → BitString) : Along c c id := ⟨_,id_mem_FP,fun _ => rfl⟩

theorem Along.trans (h : Along d c f) (v : Along b d g) : Along b c (fun x => f (g x)) := by
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨w,hw,we⟩ := v
  exact ⟨_,mem_FP_comp hw hu,fun x => by simp [we,eq]⟩

theorem Small.pull (h : Small c n) (v : Along d c f) : Small d (fun x => n (f x)) := by
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨w,hw,we⟩ := v
  exact ⟨_,hu.comp hw,fun x => by simp [we,eq]⟩

theorem Item.pull {a : α → K} (h : Item c a) (v : Along d c f) : Item d (fun x => a (f x)) := by
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨w,hw,we⟩ := v
  exact ⟨fun z => u (w z),fun t => (hu t).comp hw,fun x => by simp [we,eq]⟩

theorem Test.pull {p : α → Prop} (h : Test c p) (v : Along d c f) : Test d (fun x => p (f x)) := by
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨w,hw,we⟩ := v
  exact ⟨_,hu.comp hw,fun x => by simp [we,eq]⟩

theorem Small.machine (h : Small c n) : Polytime c unary n := by
  obtain ⟨u,hu,eq⟩ := h
  exact realize _ _ _ _ hu.mem_FP (fun x => congrArg unary (eq x))

theorem small (h : Polytime c unary n) : Small c n := by
  obtain ⟨g,hg,eq⟩ := extend h
  exact ⟨_,UnaryFn.length hg,fun x => by simpa [unary] using congrArg List.length (eq x)⟩

theorem Small.const (r : ℕ) : Small c (fun _ => r) := ⟨_,UnaryFn.const r,fun _ => rfl⟩

theorem Small.bin (op : ℕ → ℕ → ℕ)
    (rule : ∀ {u v : BitString → ℕ}, UnaryFn u → UnaryFn v → UnaryFn (fun z => op (u z) (v z)))
    (hn : Small c n) (hm : Small c m) : Small c (fun x => op (n x) (m x)) := by
  obtain ⟨u,hu,eq⟩ := hn
  obtain ⟨v,hv,he⟩ := hm
  exact ⟨_,rule hu hv,fun x => by rw [eq,he]⟩

theorem Small.add (hn : Small c n) (hm : Small c m) : Small c (fun x => n x+m x) :=
  Small.bin (·+·) UnaryFn.add hn hm
theorem Small.mul (hn : Small c n) (hm : Small c m) : Small c (fun x => n x*m x) :=
  Small.bin (·*·) UnaryFn.mul hn hm
theorem Small.sub (hn : Small c n) (hm : Small c m) : Small c (fun x => n x-m x) :=
  Small.bin (·-·) UnaryFn.sub hn hm
theorem Small.div (hn : Small c n) (hm : Small c m) : Small c (fun x => n x/m x) :=
  Small.bin (·/·) UnaryFn.div hn hm
theorem Small.mod (hn : Small c n) (hm : Small c m) : Small c (fun x => n x%m x) :=
  Small.bin (·%·) UnaryFn.mod hn hm
theorem Small.lt (hn : Small c n) (hm : Small c m) : Test c (fun x => n x<m x) := by
  obtain ⟨u,hu,eq⟩ := hn
  obtain ⟨v,hv,he⟩ := hm
  exact ⟨_,FPPred.lt hu hv,fun x => by rw [eq,he]⟩
theorem Small.eq (hn : Small c n) (hm : Small c m) : Test c (fun x => n x=m x) := by
  obtain ⟨u,hu,eq⟩ := hn
  obtain ⟨v,hv,he⟩ := hm
  exact ⟨_,FPPred.eq hu hv,fun x => by rw [eq,he]⟩

theorem Item.const (v : K) : Item c (fun _ => v) := ⟨_,Fast.const v,fun _ => rfl⟩

theorem Item.bin [Fintype K] [Fintype L] (op : K → L → G) {a : α → K} {l : α → L}
    (ha : Item c a) (hl : Item c l) : Item c (fun x => op (a x) (l x)) := by
  obtain ⟨u,hu,eq⟩ := ha
  obtain ⟨v,hv,he⟩ := hl
  exact ⟨_,Fast.bin op hu hv,fun x => by rw [eq,he]⟩

theorem Item.ite {p : α → Prop} [DecidablePred p] {a l : α → K}
    (hp : Test c p) (ha : Item c a) (hl : Item c l) :
    Item c (fun x => if p x then a x else l x) := by
  obtain ⟨u,hu,eq⟩ := ha
  obtain ⟨v,hv,he⟩ := hl
  obtain ⟨w,hw,wp⟩ := hp
  exact ⟨_,Fast.ite hw hu hv,fun x => by simp [wp,eq,he]⟩

def Available (c : α → BitString) (n m : α → ℕ) (A : α → Grid K) :=
  ∀ ⦃β : Type⦄ ⦃d : β → BitString⦄ ⦃f : β → α⦄, Along d c f →
    ∀ ⦃i j : β → ℕ⦄, Small d i → Small d j → (∀ x, i x<n (f x)) → (∀ x, j x<m (f x)) →
      Item d (fun x => A (f x) (i x) (j x))

theorem available {e : Fin q ≃ K} {A : α → Grid K} (h : Cells e c n m A) :
    Available c n m A := by
  obtain ⟨B,hB,eq⟩ := h
  rintro β d f ⟨u,hu,he⟩ i j ⟨v,hv,ve⟩ ⟨w,hw,we⟩ hi hj
  exact ⟨_,access hB hu hv hw,fun x => by rw [he,ve,we,eq _ _ (hi x) _ (hj x)]⟩

def cellCode (c : α → BitString) (n m : α → ℕ) (p : (x : α) × Fin (n x) × Fin (m x)) :=
  indexCode ((c p.1,p.2.1),p.2.2)

theorem cells [Fintype K] (e : Fin q ≃ K) {A : α → Grid K} (h : Available c n m A) :
    Cells e c n m A := by
  have src : Along (cellCode c n m) c Sigma.fst := by
    refine ⟨_,mem_FP_comp payload_fp payload_fp,fun x => ?_⟩
    simp only [cellCode,indexCode,encodePair,Function.comp_apply,payload_block]
  have left : Small (cellCode c n m) (fun p => p.2.1.val) := by
    refine ⟨_,UnaryFn.length (mem_FP_comp payload_fp pop_fp),fun p => ?_⟩
    simp [cellCode,indexCode,encodePair,payload_block,unary]
  have right : Small (cellCode c n m) (fun p => p.2.2.val) := by
    refine ⟨_,UnaryFn.length pop_fp,fun p => ?_⟩
    simp [cellCode,indexCode,encodePair,unary]
  obtain ⟨g,hg,eq⟩ := h src left right (fun x => x.2.1.isLt) (fun x => x.2.2.isLt)
  let B : Table K := fun z i j => g (indexCode ((z,i),j))
  refine ⟨B,MatrixTape.toReads e ?_,fun x i hi j hj => eq ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩⟩
  intro u i j hu hi hj v
  have code := ImageNumbering.makePair (ImageNumbering.makePair hu hi.mem_FP) hj.mem_FP
  exact (hg v).comp code

variable [Field K] [Fintype K]

theorem prior (e : Fin q ≃ K) (c : α → BitString) (n m k : α → ℕ) (A : α → ℕ → Grid K)
    (hm : Small c m) :
    let d := snapshot e c n m k A
    Along d c Sigma.fst ∧ Small d (fun p => p.2.val) ∧
      Available d (fun p => n p.1) (fun p => m p.1) (fun p => A p.1 p.2) := by
  obtain ⟨M,hM,me⟩ := hm
  refine ⟨⟨_,payload_fp,fun p => payload_block _ _⟩,?_,?_⟩
  · refine ⟨_,UnaryFn.length (mem_FP_comp pop_fp payload_fp),fun p => ?_⟩
    simp [snapshot,encodePair,payload_block,unary]
  apply available (e:=e)
  refine ⟨_,data_fp e hM id_mem_FP,fun p => ?_⟩
  simp only [id_eq,snapshot,data,encodePair,pop_block,payload_block,me]
  exact (Lax641446.MatrixTape.exact_entry e _ _ _).2

def advanceTable (e : Fin q ≃ K) (n m : BitString → ℕ) (B : Table K) (w : BitString) :=
  state e n m (payload w) (counter w+1) (B w)

omit [Field K] [Fintype K] in
theorem invariantTable (e : Fin q ≃ K) (n m : BitString → ℕ) (I B : Table K)
    (z : BitString) (t : ℕ) :
    ((advanceTable e n m B)^[t] (state e n m z 0 (I z))).length=budget q n m z t := by
  suffices ∃ X, (advanceTable e n m B)^[t] (state e n m z 0 (I z))=state e n m z t X by
    obtain ⟨X,hX⟩ := this
    rw [hX,MatrixIteration.length]
  induction t with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨X,hX⟩ := ih
    rw [Function.iterate_succ_apply',hX,advanceTable]
    have src : payload (state e n m z t X)=z := payload_block _ _
    have count : counter (state e n m z t X)=t := by
      simp [counter,state,encodePair,payload_block,unary]
    rw [src,count]
    exact ⟨_,rfl⟩

/--
---
conclusion: Lax641446.ArrayWriters.iterate
---
Pack the array and copy the input and counter at each step.
On arbitrary tapes the state has an explicit polynomial length
bound. On encoded inputs the hypothesis on valid entries suffices
to identify the next packed array, by induction up to the time limit.
-/
theorem iterate {α K : Type} [Field K] [Fintype K] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (n m k : α → ℕ) (A : α → ℕ → Grid K)
    (hn : Polytime c unary n) (hm : Polytime c unary m) (hk : Polytime c unary k)
    (init : Cells e c n m (fun x => A x 0))
    (step : Cells e (snapshot e c n m k A) (fun p => n p.1) (fun p => m p.1)
      (fun p => A p.1 (p.2.val+1))) :
    Cells e c n m (fun x => A x (k x)) := by
  obtain ⟨N,hN,en⟩ := small hn
  obtain ⟨M,hM,em⟩ := small hm
  obtain ⟨T,hT,et⟩ := small hk
  obtain ⟨I,hI,ei⟩ := init
  obtain ⟨B,hB,eb⟩ := step
  have C : UnaryFn counter := UnaryFn.length (mem_FP_comp pop_fp payload_fp)
  have initial := state_fp e hN hM id_mem_FP (UnaryFn.const 0) hI
  have inc : advanceTable e N M B ∈ FP := state_fp e hN hM payload_fp (C.add (UnaryFn.const 1)) hB
  have L : UnaryFn List.length := unaryLength_mem_FP
  have bound : UnaryFn (fun z => budget q N M z (T z)) :=
    ((L.add L).add (UnaryFn.const 1)).add (((hT.add hT).add (UnaryFn.const 1)).add
      ((hN.mul hM).mul (UnaryFn.const q)))
  have result := iterate_mem_FP inc initial hT.mem_FP bound.mem_FP (fun z i hi => by
    simp only [id_eq,List.length_replicate,invariantTable,budget] at hi ⊢
    omega)
  simp only [id_eq,List.length_replicate] at result
  refine ⟨_,data_fp e hM result,fun x => ?_⟩
  let z := c x
  have exactState (t : ℕ) (ht : t≤k x) :
      (advanceTable e N M B)^[t] (state e N M z 0 (I z))=state e N M z t (A x t) := by
    induction t with
    | zero =>
      simp only [Function.iterate_zero_apply,state,z,en,em,same_pack e _ _ _ _ (ei x)]
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih (by omega),advanceTable]
      have src : payload (state e N M z t (A x t))=z := payload_block _ _
      have count : counter (state e N M z t (A x t))=t := by
        simp [counter,state,encodePair,payload_block,unary]
      rw [src,count]
      have correct := eb ⟨x,⟨t,ht⟩⟩
      simp only [snapshot] at correct
      simp only [state,z,en,em,same_pack e _ _ _ _ correct]
  rw [et,exactState _ le_rfl]
  have res := recover e N M (c x) (k x) (A x (k x))
  rw [en,em] at res
  exact res

end Lax641446Proofs.ArrayWriters
