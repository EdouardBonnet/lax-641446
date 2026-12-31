import Lax641446.NormalizationWriters
import Lax641446Proofs.EliminationWriters
import Lax641446Proofs.RowNormalization

namespace Lax641446Proofs.NormalizationWriters
open Lax641446.SpanWriters Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.RowElimination Lax641446.MatrixIteration Lax641446.EliminationWriters
open Lax641446.RowNormalization
open Lax641446Proofs.SpanWriters Lax641446Proofs.FieldLoops Lax641446Proofs.MatrixEncoding
open Lax641446Proofs.MatrixTape
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

variable {K : Type} [Field K] [DecidableEq K] {n m d : ℕ}

def supported (n : ℕ) (B : Grid K) (j : ℕ) :=
  (List.range n).any fun i => decide (B i j ≠ 0)

def point (n m : ℕ) (B : Grid K) := (List.range m).findIdx (supported n B)

def pick (n : ℕ) (B : Grid K) (j : ℕ) :=
  (List.range n).findIdx fun i => decide (B i j ≠ 0)

def normal (n : ℕ) (B : Grid K) (j l : ℕ) :=
  let i := pick n B j
  if i<n then (B i j)⁻¹ * B i l else 0

def step (n m t : ℕ) (B : Grid K) : Grid K := fun i l =>
  let j := point n m B
  let x := normal n B j l
  if j<m then (if i=n+t then x else B i l-B i j*x) else B i l

def view (m : ℕ) (B : Grid K) (i : ℕ) : Row K m := fun l => B i l

theorem point_eq (n m : ℕ) (B : Grid K) :
    point n m B = ((first (rows n m B)).map Fin.val).getD m := by
  have aux : (List.finRange m).map Fin.val=List.range m := by
    apply List.ext_getElem (by simp)
    intro i h h'
    simp
  have eq : (first (rows n m B)).map Fin.val = (List.range m).find? (supported n B) := by
    rw [←aux,List.find?_map]
    simp only [first,rows,List.any_map,Function.comp_def,supported]
  rw [eq,List.find?_eq_getElem?_findIdx]
  unfold point
  generalize hk : (List.range m).findIdx (supported n B) = k
  by_cases h : k<m
  · rw [List.getElem?_range h]
    rfl
  · have le := List.findIdx_le_length (xs:=List.range m) (p:=supported n B)
    rw [hk,List.length_range] at le
    rw [List.getElem?_eq_none (by simp; omega)]
    exact le_antisymm le (Nat.le_of_not_lt h)

theorem normal_eq (n : ℕ) (B : Grid K) (j l : Fin m) :
    normal n B j l=pivot (rows n m B) (· j) l := by
  unfold pivot
  rw [List.find?_eq_getElem?_findIdx,rows,List.findIdx_map,List.getElem?_map]
  change _ = (match ((List.range n)[pick n B j]?).map (fun i => fun k : Fin m => B i k) with
    | none => (0 : Row K m)
    | some v => (v j)⁻¹ • v) l
  by_cases h : pick n B j < n
  · rw [List.getElem?_range h]
    simp [normal,h]
  · rw [List.getElem?_eq_none (by simpa using le_of_not_gt h)]
    simp [normal,h]

theorem saved {B : Grid K} {j : Fin m} (hj : first (rows n m B)=some j) (t : ℕ) :
    view m (step n m t B) (n+t) = pivot (rows n m B) (· j) := by
  funext l
  simp [view,step,point_eq,hj,j.isLt,normal_eq]

theorem projected {B : Grid K} {j : Fin m} (hj : first (rows n m B)=some j)
    {t i : ℕ} (hi : i<n+t) :
    view m (step n m t B) i =
      view m B i - view m B i j • pivot (rows n m B) (· j) := by
  funext l
  simp [view,step,point_eq,hj,j.isLt,hi.ne,normal_eq]

theorem active {B : Grid K} {j : Fin m} (hj : first (rows n m B)=some j) (t : ℕ) :
    rows n m (step n m t B)=eliminate (rows n m B) (· j) := by
  unfold eliminate
  simp only [RowElimination.tabulate_eq]
  change rows n m _ = List.map _ (List.map _ (List.range n))
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact projected hj (t:=t) (lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_add_right _ _))

theorem localStep (n m d t : ℕ) (B C : Grid K) (h : agree (n+d) m B C) :
    agree (n+d) m (step n m t B) (step n m t C) := by
  have r : rows n m B=rows n m C :=
    EliminationWriters.same_rows.mpr fun i hi => h i (by omega)
  intro i hi l hl
  simp only [step,point_eq,r,h i hi l hl]
  cases hj : first (rows n m C) with
  | none => simp
  | some j =>
    have heq : normal n B j l=normal n C j l := by
      rw [normal_eq n B j ⟨l,hl⟩,normal_eq n C j ⟨l,hl⟩,r]
    simp [heq,h i hi j j.isLt]

theorem sweep (G : ℕ → Grid K) (next : ∀ k, G (k+1)=step n m k (G k)) (k : ℕ)
    (R : Fin d → Row K m) (T : Fin d → Fin m)
    (hs : select (rows n m (G k)) d = some (R,T)) :
    (∀ i : Fin d, view m (G (k+d)) (n+k+i.val) = R i) ∧
    (∀ r < n+k, view m (G (k+d)) r =
      view m (G k) r - ∑ i, view m (G k) r (T i) • R i) := by
  induction d generalizing k with
  | zero => exact ⟨fun i => Fin.elim0 i,by simp⟩
  | succ d ih =>
    rw [select] at hs
    cases hj : first (rows n m (G k)) with
    | none => simp [hj] at hs
    | some j =>
      cases hr : select (eliminate (rows n m (G k)) (· j)) d with
      | none => simp [hj,hr] at hs
      | some pair =>
        obtain ⟨S,U⟩ := pair
        have h' : select (rows n m (G (k+1))) d = some (S,U) := by
          rw [next,active hj,hr]
        obtain ⟨hsaved,hproj⟩ := ih _ _ _ h'
        simp only [hj,hr,Option.bind_some,Option.map_some,Option.some.injEq,
          Lax641446.RowNormalization.extend,RowElimination.tabulate_eq,Prod.mk.injEq] at hs
        obtain ⟨rfl,rfl⟩ := hs
        rw [show k+(d+1)=k+1+d by omega]
        constructor
        · intro i
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.val_zero,Nat.add_zero,Fin.cons_zero]
            rw [hproj _ (by omega),next,saved hj]
          | succ i =>
            simp only [Fin.cons_succ,Fin.val_succ]
            rw [show n+k+(i.val+1)=n+(k+1)+i.val by omega]
            exact hsaved i
        · intro r hr
          rw [hproj r (by omega),next,projected hj hr,Fin.sum_univ_succ]
          simp only [Fin.cons_zero,Fin.cons_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
            sub_smul,smul_sub,Finset.smul_sum,Finset.sum_sub_distrib,smul_smul]
          abel

variable {N M D : BitString → ℕ} {A : Table K}
theorem point_fp (hn : UnaryFn N) (hm : UnaryFn M) (ha : Access A) :
    UnaryFn (fun z => point (N z) (M z) (A z)) := by
  have hit : FPPred fun w => supported (N (pairFst w)) (A (pairFst w)) (pairSnd w).length = true := by
    have src := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
    have entry := ha src UnaryFn.index UnaryFn.index.lift
    apply (FPPred.exists_lt hn.lift (entry 0).not).of_iff
    intro z
    simp [supported]
  apply (hm.find hit).of_eq
  intro z
  simp [point]

theorem pick_fp {J : BitString → ℕ} (hn : UnaryFn N) (hj : UnaryFn J) (ha : Access A) :
    UnaryFn (fun z => pick (N z) (A z) (J z)) := by
  have entry := ha Cobham.fstBlock_mem_FP UnaryFn.index hj.lift
  apply (hn.find (entry 0).not).of_eq
  intro z
  simp only [pick,pairFst_pair,pairSnd_pair,List.length_replicate]

variable [Fintype K]

theorem step_fp (hn : UnaryFn N) (hm : UnaryFn M) (hd : UnaryFn D) (ha : Access A) :
    Access (fun z => step (N z) (M z) (D z) (A z)) := by
  intro u i l hu hi hl
  have pointFast := point_fp hn hm ha
  have hj := pointFast.comp hu
  have hk := (pick_fp hn pointFast ha).comp hu
  have inv := Fast.bin (fun x _ : K => x⁻¹) (ha hu hk hj) (Fast.const 0)
  have norm := Fast.ite (FPPred.lt hk (hn.comp hu))
    (Fast.bin (·*·) inv (ha hu hk hl)) (Fast.const 0)
  have proj := Fast.bin (·-·) (ha hu hi hl) (Fast.bin (·*·) (ha hu hi hj) norm)
  exact Fast.ite (FPPred.lt hj (hm.comp hu))
    (Fast.ite (FPPred.eq hi ((hn.add hd).comp hu)) norm proj) (ha hu hi hl)

/--
---
conclusion: Lax641446.NormalizationWriters.normalize
---
Search for the least supported column and the first generator
nonzero there. The bounded matrix machine saves its normalized
row and updates all earlier rows. Induction on the remaining steps
identifies the effect on each saved row with back substitution.
-/
theorem normalize {K : Type} [Field K] [DecidableEq K] [Fintype K] {q : ℕ}
    (e : Fin q ≃ K) (n m d : BitString → ℕ) (A : Table K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (hd : Polytime id unary d)
    (ha : Reads e A) :
    ∃ B : Table K, Reads e B ∧ ∀ z R t, select (rows (n z) (m z) (A z)) (d z) = some (R,t) →
      ∀ (i : Fin (d z)) (j : Fin (m z)), B z i.val j.val = R i j := by
  let f : Step K := fun z => step (n z) (m z)
  have N := unary_of_machine hn
  have total := machine_of_unary (N.add (unary_of_machine hd))
  have run := Lax641446.MatrixIteration.run e (fun z => n z + d z) m d A f total hm hd ha
    (fun z t => localStep (n z) (m z) (d z) t)
  have machine (u : BitString → BitString) (i : BitString → ℕ) (B : Table K)
      (hu : Polytime id id u) (hi : Polytime id unary i) (hB : Reads e B) :
      Reads e (fun z => f (u z) (i z) (B z)) := by
    obtain ⟨g,hg,eq⟩ := Lax641446Proofs.MatrixEncoding.extend hu
    have h : u ∈ FP := mem_FP_of_eq hg eq
    exact toReads e (step_fp (N.comp h) ((unary_of_machine hm).comp h)
      (unary_of_machine hi) (access hB))
  obtain ⟨B,hB,ok⟩ := run machine
  refine ⟨fun z i => B z (n z+i),toReads e ?_,?_⟩
  · intro u i j hu hi hj
    exact access hB hu ((N.comp hu).add hi) hj
  intro z R t hs i j
  have h := sweep (n:=n z) (applySteps A f z) (fun _ => rfl) 0 R t hs
  have eq := congrFun (h.1 i) j
  simp only [view,Nat.add_zero,Nat.zero_add] at eq
  exact (ok z _ (Nat.add_lt_add_left i.isLt _) _ j.isLt).trans eq

end Lax641446Proofs.NormalizationWriters
