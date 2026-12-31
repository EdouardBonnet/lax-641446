import Lax641446.TowerPencilWriters
import Lax641446Proofs.NormalizationWriters
import Lax641446Proofs.TowerValueWriters
import Lax641446Proofs.TowerComputedPencil

namespace Lax641446Proofs.TowerPencilWriters
open Lax641446.GapReduction Lax641446.SpanWriters Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.TowerMatrixCode Lax641446.MatrixEncoding
open Lax641446.EliminationWriters Lax641446.TowerPencilWriters Lax641446.MatrixIteration
open Lax641446.RowElimination Lax641446.RowNormalization Lax641446.TowerTupleList
open Lax641446.TowerValueWriters
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.SpanWriters Lax641446Proofs.FieldLoops
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

variable {K : Type} [Field K] {q : ℕ}

def multiply (b : ℕ) (X V : Grid K) : Grid K :=
  fun i t => ∑ a ∈ Finset.range b, X i a*V t a

theorem multiply_fp [Fintype K] [CharP K 2] {b : BitString → ℕ} {X V : Table K}
    (hb : UnaryFn b) (hx : Access X) (hv : Access V) :
    Access (fun z => multiply (b z) (X z) (V z)) := by
  intro u i t hu hi ht
  unfold multiply
  apply sums (hb.comp hu)
  have h := mem_FP_comp Cobham.fstBlock_mem_FP hu
  exact Fast.bin (·*·) (hx h hi.lift UnaryFn.index) (hv h ht.lift UnaryFn.index)

variable [DecidableEq K]

theorem product_eq (e : Fin q ≃ K) (s n : ℕ) (X V : Grid K)
    (sol : rows (dimension (2^s) n) (dimension (2^s) n) X =
      solve (Lax641446.TowerEquationList.equations e (by positivity : 0<2^s) n (bound (2^s) n)))
    (read : ∀ (t : Fin (enumerate e s n).length) (a : Fin (dimension (2^s) n)),
      V t a=matrix e s n t a) :
    rows (dimension (2^s) n) (enumerate e s n).length (multiply (dimension (2^s) n) X V) =
      Lax641446.TowerEquationList.generators e s n := by
  unfold Lax641446.TowerEquationList.generators
  simp only [←sol,RowElimination.tabulate_eq,rows,List.map_map]
  apply List.map_congr_left
  intro i _
  funext t
  change (∑ a ∈ Finset.range (dimension (2^s) n), X i a * V t a) =
    ∑ a : Fin (dimension (2^s) n), X i a*matrix e s n t a
  rw [Finset.sum_range]
  simp only [read]

theorem succeeds [Fintype K] [CharP K 2] (e : Fin q ≃ K) (s : ℕ) (pos : 0<s)
    (size : q=(2^s)^2) (room : 2^s+1<q-2^s) (d : ℕ) :
    ∃ R t, select (Lax641446.TowerEquationList.generators e s (level s d)) d=some (R,t) := by
  have card : Fintype.card K=q := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  rw [←card] at room
  have many : (1:ℝ) ≤ (Fintype.card K-2^s:ℕ) := by exact_mod_cast (by omega : 1≤Fintype.card K-2^s)
  obtain ⟨_,rank,_⟩ := Lax641446.TowerEquationList.span_bound e s pos (card.trans size)
    (level s d) room (2*((2^s:ℕ)+1:ℕ)) (le_mul_of_one_le_right (by positivity) many)
  have reach : d≤(2^s)^(level s d) := Nat.le_pow_clog (Nat.one_lt_pow pos.ne' (by decide)) d
  obtain ⟨R,t,h,_,_⟩ := Lax641446.RowNormalization.systematic _ _ (reach.trans rank)
  exact ⟨R,t,h⟩

/--
---
conclusion: Lax641446.TowerPencilWriters.compile
---
Read and solve the equations. Each entry of the evaluated array
is a bounded dot product with the computed tuple matrix. These
rows span a space of dimension at least the address width, so
the polynomial-time normalization yields the specified pencil.
-/
theorem compile {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) (system : System e s) : Pencil e s := by
  obtain ⟨k,A,hk,ha,eqA⟩ := system
  have hr : 2≤2^s := Nat.one_lt_pow pos.ne' (by decide)
  obtain ⟨b,hb,eqB⟩ := TowerValueWriters.machine (Lax641446.TowerParameterWriters.parameters (2^s) q hr).2.2.2.1
  obtain ⟨d,m,hd,hm,_,spec⟩ := Lax641446.TowerSpanWriters.parameters q s pos
  obtain ⟨V,hv,read⟩ := Lax641446.TowerValueWriters.entries e s pos size
  obtain ⟨X,hx,sol⟩ := Lax641446.EliminationWriters.kernel e k b A hk (machine_of_unary hb) ha
  have prod := MatrixTape.toReads e (multiply_fp hb (access hx) (access hv))
  obtain ⟨B,hB,result⟩ := Lax641446.NormalizationWriters.normalize e b m d _ (machine_of_unary hb) hm hd prod
  refine ⟨fun z t i => B z i t,MatrixTape.toReads e ?_,?_⟩
  · intro u t i hu ht hi
    exact access hB hu hi ht
  intro F t i
  have dim : b (encodeFormula F)=dimension (2^s) (level s (width F)) := eqB F
  have len : m (encodeFormula F)=(enumerate e s (level s (width F))).length :=
    (spec F).2.1.trans (TowerTupleWriters.cardinal e s pos size _).symm
  have eq := sol (encodeFormula F)
  rw [dim,eqA] at eq
  have h := result (encodeFormula F)
  rw [dim,len,(spec F).1,product_eq e s _ _ _ eq (read F)] at h
  obtain ⟨R,T,ok⟩ := succeeds e s pos size room (width F)
  rw [compute,ok]
  exact h R T ok i t

end Lax641446Proofs.TowerPencilWriters
