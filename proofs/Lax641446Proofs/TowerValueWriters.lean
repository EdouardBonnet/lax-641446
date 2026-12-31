import Lax641446.TowerValueWriters
import Lax641446Proofs.TowerTupleWriters

namespace Lax641446Proofs.TowerValueWriters
open Lax641446.GapReduction Lax641446.SpanWriters Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.TowerMatrixCode Lax641446.TowerTupleList
open Lax641446.TowerValueWriters Lax641446.TowerParameterWriters
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.SpanWriters Lax641446Proofs.FieldLoops
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax641446Proofs.TowerParameterWriters

variable {K : Type} [Field K] {q : ℕ}
abbrev windowSize := Lax641446.TowerGroundMatrix.width

def readEntry (r n H : ℕ) (v : ℕ → K) (a : ℕ) :=
  let w := windowSize r H
  let t := v n
  (t^(a%w) / (t^r-t)^H) * ∏ i ∈ Finset.range n, v i ^ (a/w/r^i%r)

theorem correct [DecidableEq K] (e : Fin q ≃ K) (s n : ℕ)
    (t : Fin (enumerate e s n).length) (a : Fin (dimension (2^s) n))
    (v : ℕ → K) (ok : ∀ i : Fin (n+1), v i = tuple e s n t i) :
    readEntry (2^s) n (bound (2^s) n) v a = matrix e s n t a := by
  have h := ok (Fin.last n)
  rw [Fin.val_last] at h
  unfold readEntry
  simp only [Finset.prod_range,h,fun i : Fin n => show v i=tuple e s n t i.castSucc from ok i.castSucc]
  rfl

theorem machine {f : Formula → ℕ} (h : Lax641446.TowerParameterWriters.Reads f) : Machine f := by
  obtain ⟨g,hg,h⟩ := Lax641446Proofs.MatrixEncoding.extend h
  exact ⟨_,UnaryFn.length hg,fun F => by
    simpa [Lax641446.MatrixEncoding.unary] using congrArg List.length (h F)⟩

theorem digit {a i : BitString → ℕ} (ha : UnaryFn a) (hi : UnaryFn i) (r : ℕ) :
    UnaryFn (fun z => a z/r^(i z)%r) := by
  have p := (UnaryFn.const r).powMin hi (ha.add (UnaryFn.const 1))
  apply ((ha.div p).mod (UnaryFn.const r)).of_eq
  intro z
  rcases le_total (r^(i z)) (a z+1) with le|le
  · rw [min_eq_left le]
  · rw [min_eq_right le,Nat.div_eq_of_lt (Nat.lt_succ_self _),Nat.div_eq_of_lt (by omega)]

variable [Fintype K]
theorem power {f : BitString → K} {n : BitString → ℕ} (hf : Fast f) (hn : UnaryFn n) :
    Fast (fun z => f z ^ n z) := by
  have h : Fast (fun w => f (pairFst w)) := fun v => (hf v).comp Cobham.fstBlock_mem_FP
  exact (products (f:=fun z _ => f z) hn h).congr (fun z => by simp)

theorem read_fp {V : Table K} {n H : BitString → ℕ} (r : ℕ)
    (hn : UnaryFn n) (hH : UnaryFn H) (hv : Access V) :
    Access (fun z j => readEntry r (n z) (H z) (V z j)) := by
  intro u j a hu hj ha
  have t := hv hu hj (hn.comp hu)
  have w := (((UnaryFn.const (r+1)).mul hH).add (UnaryFn.const 1)).comp hu
  have num := power t (ha.mod w)
  have den := power (Fast.bin (·-·) (power t (UnaryFn.const r)) t) (hH.comp hu)
  unfold readEntry
  apply Fast.bin (·*·) (Fast.bin (·/·) num den)
  apply products (hn.comp hu)
  have src := mem_FP_comp Cobham.fstBlock_mem_FP hu
  exact power (hv src hj.lift UnaryFn.index) (digit (ha.div w).lift UnaryFn.index r)

/--
---
conclusion: Lax641446.TowerValueWriters.entries
---
Division and remainder recover the exponent and monomial digits
in the packed column order. Powers use repeated field products.
The tuple reader supplies each factor and the common denominator.
-/
theorem entries {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2) :
    ∃ V : Table K, Lax641446.SpanWriters.Reads e V ∧ ∀ F (t : Fin (sizeOfList e s (width F)))
      (a : Fin (dimension (2^s) (level s (width F)))),
      V (encodeFormula F) t a=matrix e s (level s (width F)) t a := by
  obtain ⟨V,hV,ok⟩ := Lax641446.TowerTupleWriters.coordinates e s pos size
  obtain ⟨n,hn,eq⟩ := machineLevel (2^s)
  have hr : 2≤2^s := Nat.one_lt_pow pos.ne' (by decide)
  obtain ⟨H,hH,he⟩ := machine (Lax641446.TowerParameterWriters.parameters (2^s) q hr).2.2.1
  refine ⟨_,MatrixTape.toReads e (read_fp (2^s) hn hH (access hV)),fun F t a => ?_⟩
  rw [eq,he]
  exact correct e s _ t a _ (ok F t)

end Lax641446Proofs.TowerValueWriters
