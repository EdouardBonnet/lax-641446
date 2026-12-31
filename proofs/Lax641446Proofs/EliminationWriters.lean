import Lax641446.EliminationWriters
import Lax641446Proofs.MatrixIteration
import Lax641446Proofs.RowElimination

namespace Lax641446Proofs.EliminationWriters
open Lax641446.SpanWriters Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.RowElimination Lax641446.MatrixIteration Lax641446.EliminationWriters
open Lax641446Proofs.SpanWriters Lax641446Proofs.FieldLoops Lax641446Proofs.MatrixEncoding
open Lax641446Proofs.MatrixTape
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

variable {K : Type} [Field K] [DecidableEq K] {q : ℕ}

def start : Table K := fun _ i j => if j=i then 1 else 0

def value (m : ℕ) (a : ℕ → K) (B : Grid K) (i : ℕ) := ∑ j ∈ Finset.range m, B i j * a j

def pick (m : ℕ) (a : ℕ → K) (B : Grid K) :=
  (List.range m).findIdx fun i => decide (value m a B i ≠ 0)

def normal (m : ℕ) (a : ℕ → K) (B : Grid K) (j : ℕ) :=
  let k := pick m a B
  if k<m then (value m a B k)⁻¹ * B k j else 0

def update (m : ℕ) (a : ℕ → K) (B : Grid K) : Grid K := fun i j =>
  B i j - value m a B i * normal m a B j

omit [Field K] [DecidableEq K] in
theorem same_rows {n m : ℕ} {A B : Grid K} :
    rows n m A=rows n m B ↔ agree n m A B := by
  constructor
  · intro eq i hi j hj
    have h := congrArg (fun L : List (Row K m) => L[i]?) eq
    simp only [rows,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.some.injEq] at h
    exact congrFun h ⟨j,hj⟩
  · intro h
    exact List.map_congr_left fun i hi => funext fun j => h i (List.mem_range.mp hi) j j.isLt

theorem pivot_eq (m : ℕ) (a : ℕ → K) (B : Grid K) (j : Fin m) :
    pivot (rows m m B) (dot (fun k => a k)) j=normal m a B j := by
  have p : (fun i : ℕ => decide (dot (fun k : Fin m => a k) (fun k => B i k) ≠ 0)) =
      (fun i => decide (value m a B i ≠ 0)) := by
    funext i
    simp [dot,value,Finset.sum_range]
  unfold pivot
  rw [List.find?_eq_getElem?_findIdx,rows,List.findIdx_map,List.getElem?_map]
  simp only [Function.comp_def,p]
  change (match ((List.range m)[pick m a B]?).map (fun i => fun k : Fin m => B i k) with
    | none => (0 : Row K m)
    | some v => (dot (fun k => a k) v)⁻¹ • v) j = _
  by_cases h : pick m a B < m
  · rw [List.getElem?_range h]
    simp [normal,h,dot,value,Finset.sum_range]
  · rw [List.getElem?_eq_none (by simpa using le_of_not_gt h)]
    simp [normal,h]

theorem step_eq (m : ℕ) (a : ℕ → K) (B : Grid K) :
    rows m m (update m a B)=eliminate (rows m m B) (dot (fun i => a i)) := by
  unfold eliminate
  simp only [RowElimination.tabulate_eq]
  change rows m m _ = (List.map _ (List.map _ (List.range m)))
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  funext j
  change B i j - value m a B i * normal m a B j =
    B i j - dot (fun k => a k) (fun k => B i k) * pivot (rows m m B) (dot (fun k => a k)) j
  rw [pivot_eq]
  simp [dot,value,Finset.sum_range]

def transition (m : BitString → ℕ) (A : Table K) : Step K :=
  fun z t => update (m z) (A z t)

theorem represents (m : BitString → ℕ) (A : Table K) (z : BitString) (n : ℕ) :
    rows (m z) (m z) (applySteps start (transition m A) z n) = solve (rows n (m z) (A z)) := by
  induction n with
  | zero =>
    change rows (m z) (m z) (start z) = units K (m z)
    unfold rows units
    apply List.ext_getElem (by simp)
    intro i hi hj
    funext j
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    simp [start,Pi.single_apply,Fin.ext_iff]
  | succ n ih =>
    rw [applySteps,transition,step_eq,ih]
    simp only [solve,rows,List.range_succ,List.map_append,List.map_singleton,List.foldl_append,
      List.foldl_cons,List.foldl_nil]

variable [Fintype K] [CharP K 2]

def Line (a : BitString → ℕ → K) :=
  ∀ ⦃u i⦄, u∈FP → UnaryFn i → Fast fun z => a (u z) (i z)

omit [DecidableEq K] in
theorem value_fp {a : BitString → ℕ → K} {m : BitString → ℕ} {B : Table K}
    (ha : Line a) (hm : UnaryFn m) (hB : Access B) :
    Line (fun z => value (m z) (a z) (B z)) := by
  intro u i hu hi
  unfold value
  apply sums (hm.comp hu)
  have src := mem_FP_comp Cobham.fstBlock_mem_FP hu
  exact Fast.bin (·*·) (hB src hi.lift UnaryFn.index) (ha src UnaryFn.index)

theorem pick_fp {a : BitString → ℕ → K} {m : BitString → ℕ} {B : Table K}
    (ha : Line a) (hm : UnaryFn m) (hB : Access B) :
    UnaryFn (fun z => pick (m z) (a z) (B z)) := by
  have v := value_fp ha hm hB Cobham.fstBlock_mem_FP UnaryFn.index
  apply (hm.find (v 0).not).of_eq
  intro z
  simp only [pick,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem update_fp {a : BitString → ℕ → K} {m : BitString → ℕ} {B : Table K}
    (ha : Line a) (hm : UnaryFn m) (hB : Access B) :
    Access (fun z => update (m z) (a z) (B z)) := by
  intro u i j hu hi hj
  have hk := (pick_fp ha hm hB).comp hu
  have inv := Fast.bin (fun x _ : K => x⁻¹) (value_fp ha hm hB hu hk) (Fast.const 0)
  have norm : Fast (fun z => normal (m (u z)) (a (u z)) (B (u z)) (j z)) :=
    Fast.ite (FPPred.lt hk (hm.comp hu)) (Fast.bin (·*·) inv (hB hu hk hj)) (Fast.const 0)
  exact Fast.bin (·-·) (hB hu hi hj) (Fast.bin (·*·) (value_fp ha hm hB hu hi) norm)

/--
---
conclusion: Lax641446.EliminationWriters.kernel
---
The bounded field loop evaluates a left side and the first nonzero
result gives the pivot index. The normalized update uses only entries
inside the stored square. Its row list agrees with elimination, so
iteration over the ordered equations computes the required generators.
-/
theorem kernel {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (n m : BitString → ℕ) (A : Table K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (ha : Reads e A) :
    ∃ B : Table K, Reads e B ∧ ∀ z,
      rows (m z) (m z) (B z) = solve (rows (n z) (m z) (A z)) := by
  have beginRead : Reads e start := by
    apply toReads
    intro u i j _ hi hj
    exact Fast.ite (FPPred.eq hj hi) (Fast.const 1) (Fast.const 0)
  have localStep (z : BitString) (t : ℕ) (B C : Grid K) (h : agree (m z) (m z) B C) :
      agree (m z) (m z) (transition m A z t B) (transition m A z t C) := by
    apply same_rows.mp
    rw [transition,step_eq,step_eq,same_rows.mpr h]
  have run := Lax641446.MatrixIteration.run e m m n start (transition m A) hm hm hn beginRead localStep
  have machine (u : BitString → BitString) (i : BitString → ℕ) (B : Table K)
      (hu : Polytime id id u) (hi : Polytime id unary i) (hB : Reads e B) :
      Reads e (fun z => transition m A (u z) (i z) (B z)) := by
    obtain ⟨g,hg,eq⟩ := extend hu
    have h : u ∈ FP := mem_FP_of_eq hg eq
    have line : Line (fun z => A (u z) (i z)) := by
      intro v j hv hj
      exact access ha (mem_FP_comp hv h) ((unary_of_machine hi).comp hv) hj
    exact toReads e (update_fp line ((unary_of_machine hm).comp h) (access hB))
  obtain ⟨B,hB,ok⟩ := run machine
  exact ⟨B,hB,fun z => (same_rows.mpr (ok z)).trans (represents m A z (n z))⟩

end Lax641446Proofs.EliminationWriters
