import Lax641446.ClauseTableWriters
import Lax641446Proofs.ClauseNumbering
import Lax641446Proofs.FieldLoops

namespace Lax641446Proofs.ClauseTableWriters
open Lax641446.ClauseInterpolation Lax641446.MinorSlack Lax641446.GapReduction
open Lax641446.FormulaAddresses Lax641446.MatrixEncoding Lax641446.FieldLoops
open Lax641446.ClauseTableWriters Lax641446.ClauseNumbering
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.FieldLoops
open Lax641446Proofs.FormulaNameWriters
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section

abbrev W := BitString
abbrev Mask := Fin 3 → ℕ

def dim (z : W) := (count z+1).log2+1

def contains (d : ℕ) (x y : Mask) := ∀ j : Fin 3, ∀ i < d, (y j).testBit i → (x j).testBit i

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}

def triple (n : ℕ) (f : Mask → K) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f ![i,j,k]

def rows (M : Entries K) (z : W) (d : ℕ) (y : Mask) (b : Fin 3) (j : ℕ) :=
  ∑ a : Fin 3, ∑ i ∈ Finset.range d, if (y a).testBit i then M z a b i j else 0

def columns (M : Entries K) (z : W) (d : ℕ) (x y : Mask) :=
  ∏ b : Fin 3, ∏ j ∈ Finset.range d, if (x b).testBit j then rows M z d y b j else 1

def sub (d : ℕ) (x : Mask) (f : Mask → K) :=
  triple (2^d) fun y => if contains d x y then f y else 0

def packed (z : W) (y : Mask) := encodePair (z,encodePair (unary (y 0),
  encodePair (unary (y 1),unary (y 2))))

def evaluateAt (src : W → W) (M : Entries K) (f : W → Bool) (z : W) :=
  let d := dim (src z)
  triple (2^d) fun x =>
    (sub d x fun y => if f (packed (src z) y) then (1:K) else 0) *
      sub d x (columns M z d x)

def lifted {d : ℕ} (x : Index d) : Mask := fun i => (x i).val

def triples (d : ℕ) : Fin (2^d) × Fin (2^d) × Fin (2^d) ≃ Index d where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

omit [Fintype K] [CharP K 2] in
theorem triple_eq (d : ℕ) (f : Mask → K) :
    triple (2^d) f = ∑ x : Index d, f (lifted x) := by
  rw [←Equiv.sum_comp (triples d) (fun x => f (lifted x))]
  simp only [triple,Finset.sum_range,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext b
  fin_cases b <;> rfl

theorem contained {d : ℕ} (x y : Index d) :
    contains d (lifted x) (lifted y) ↔ subset y ⊆ subset x := by
  constructor
  · intro h u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h u.1 u.2 u.2.isLt (Finset.mem_filter.mp hu).2⟩
  · intro h b j hj t
    exact (Finset.mem_filter.mp (h (show (b,⟨j,hj⟩) ∈ subset y from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩))).2

omit [Fintype K] [CharP K 2] in
theorem sub_eq {d : ℕ} (x : Index d) (f : Mask → K) :
    sub d (lifted x) f = subsum x (fun y => f (lifted y)) := by
  rw [sub,triple_eq]
  simp only [contained,subsum]

omit [Fintype K] [CharP K 2] in
theorem columns_eq (M : Entries K) (z : W) (d : ℕ) (x y : Index d) :
    columns M z d (lifted x) (lifted y) =
      ∏ j ∈ subset x, ∑ i ∈ subset y, matrix M z d i j := by
  unfold subset
  simp only [Finset.prod_filter,Finset.sum_filter,Fintype.prod_prod_type,Fintype.sum_prod_type,
    columns,rows,Finset.prod_range,Finset.sum_range,lifted,Lax641446.ClauseTableWriters.matrix]
  rfl

omit [Fintype K] [CharP K 2] in
theorem agrees (src : W → W) (M : Entries K) (f : W → Bool) (z : W) (F : Formula)
    (h : src z=encodeFormula F) :
    evaluateAt src M f z=evaluate F f (matrix M z (width F)) := by
  simp only [evaluateAt,h,dim,count_correct,width,triple_eq,evaluate]
  apply Finset.sum_congr rfl
  intro x _
  simp only [sub_eq,minor,columns_eq]
  rfl

variable {n : W → ℕ} {u : W → W} {x y : W → Mask}

theorem dim_fp : UnaryFn dim := by
  change UnaryFn fun z => (count z+1).log2+1
  simpa only [Nat.log2_eq_log_two] using
    ((UnaryFn.const 2).log (count_fp.add (UnaryFn.const 1))).add (UnaryFn.const 1)

theorem bound_fp : UnaryFn (fun z => 2^dim z) := by
  apply (UnaryFn.const 2).pow_of_le dim_fp ((count_fp.add (UnaryFn.const 1)).mul (UnaryFn.const 2))
  intro z
  rw [dim,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))

def Numbers (x : W → Mask) := ∀ i, UnaryFn (fun z => x z i)

theorem Numbers.comp (hx : Numbers x) (hu : u ∈ FP) : Numbers (fun z => x (u z)) :=
  fun i => (hx i).comp hu

theorem bit {m : W → ℕ} (hm : UnaryFn m) (hn : UnaryFn n) :
    FPPred fun z => (m z).testBit (n z) := by
  apply ((bit_fpPred hm).comp (mem_FP_pair id_mem_FP hn.mem_FP)).of_iff
  intro z
  simp [Nat.testBit_eq_decide_div_mod_eq]

theorem contains_fp (hn : UnaryFn n) (hx : Numbers x) (hy : Numbers y) :
    FPPred fun z => contains (n z) (x z) (y z) := by
  have lane (b : Fin 3) : FPPred fun z =>
      ∀ i < n z, (y z b).testBit i → (x z b).testBit i := by
    apply (FPPred.forall_lt hn ((bit (hy b).lift UnaryFn.index).not.or
      (bit (hx b).lift UnaryFn.index))).of_iff
    intro z
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate,imp_iff_not_or]
  apply ((lane 0).and ((lane 1).and (lane 2))).of_iff
  intro z
  constructor
  · rintro ⟨p,q,r⟩ i
    fin_cases i
    · exact p
    · exact q
    · exact r
  · exact fun h => ⟨h 0,h 1,h 2⟩

theorem triple_fp (hn : UnaryFn n) {f : W → Mask → K}
    (h : ∀ (u : W → W) (y : W → Mask), u ∈ FP → Numbers y → Fast (fun z => f (u z) (y z))) :
    Fast (fun z => triple (n z) (f z)) := by
  unfold triple
  apply sums hn
  apply sums hn.lift
  apply sums hn.lift.lift
  have ht : Numbers (fun z => ![(pairSnd (pairFst (pairFst z))).length,
      (pairSnd (pairFst z)).length,(pairSnd z).length]) := by
    intro i
    fin_cases i
    · exact UnaryFn.index.lift.lift
    · exact UnaryFn.index.lift
    · exact UnaryFn.index
  exact h _ _ (mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
    Cobham.fstBlock_mem_FP) ht

theorem sub_fp (hm : UnaryFn n) (hn : UnaryFn fun z => 2^n z) (hx : Numbers x)
    {f : W → Mask → K}
    (h : ∀ (u : W → W) (y : W → Mask), u ∈ FP → Numbers y → Fast (fun z => f (u z) (y z))) :
    Fast (fun z => sub (n z) (x z) (f z)) := by
  unfold sub
  apply triple_fp hn
  intro u y hu hy
  exact Fast.ite (contains_fp (hm.comp hu) (hx.comp hu) hy) (h _ _ hu hy) (Fast.const 0)

omit [CharP K 2] in
theorem eachSum {f : W → Fin 3 → K} (h : ∀ b, Fast (fun z => f z b)) :
    Fast (fun z => ∑ b, f z b) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact Fast.bin (·+·) (h _) (Fast.bin (·+·) (h _) (h _))

omit [CharP K 2] in
theorem eachProd {f : W → Fin 3 → K} (h : ∀ b, Fast (fun z => f z b)) :
    Fast (fun z => ∏ b, f z b) := by
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  exact Fast.bin (·*·) (h _) (Fast.bin (·*·) (h _) (h _))

def Accessible (M : Entries K) :=
  ∀ {u : W → W} {i j : W → ℕ}, u ∈ FP → UnaryFn i → UnaryFn j → ∀ a b,
    Fast fun z => M (u z) a b (i z) (j z)

omit [Fintype K] [CharP K 2] in
theorem access_fp (e : K ≃ Fin q) (M : Entries K) (access : ∀ i j, Polytime indexCode (code e)
    (fun p => M p.1.1 i j p.1.2 p.2)) : Accessible M := by
  intro u i j hu hi hj a b v
  obtain ⟨g,hg,eq⟩ := extend (access a b)
  have num : Polytime indexCode unary (fun p => (e (M p.1.1 a b p.1.2 p.2)).val) :=
    realize _ _ _ g hg (fun p => eq p)
  exact (FPPred.eq (call2 num hu hi hj) (UnaryFn.const (e v).val)).of_iff fun _ => by simp [Fin.val_inj]

theorem rows_fp {M : Entries K} (h : Accessible M) (hu : u ∈ FP) (hn : UnaryFn n)
    (hy : Numbers y) (b : Fin 3) {j : W → ℕ} (hj : UnaryFn j) :
    Fast (fun z => rows M (u z) (n z) (y z) b (j z)) := by
  unfold rows
  apply eachSum
  intro a
  apply sums hn
  apply Fast.ite (bit (hy a).lift UnaryFn.index)
  · exact h (mem_FP_comp Cobham.fstBlock_mem_FP hu) UnaryFn.index hj.lift a b
  · exact Fast.const 0

theorem columns_fp {M : Entries K} (h : Accessible M) (hu : u ∈ FP) (hn : UnaryFn n)
    (hx : Numbers x) (hy : Numbers y) :
    Fast (fun z => columns M (u z) (n z) (x z) (y z)) := by
  unfold columns
  apply eachProd
  intro b
  apply products hn
  apply Fast.ite (bit (hx b).lift UnaryFn.index)
  · exact rows_fp h (mem_FP_comp Cobham.fstBlock_mem_FP hu) hn.lift
      (hy.comp Cobham.fstBlock_mem_FP) b UnaryFn.index
  · exact Fast.const 1

theorem pair_time {v : W → W} (hu : u ∈ FP) (hv : v ∈ FP) :
    (fun z => encodePair (u z,v z)) ∈ FP :=
  Cobham.appendFn_mem_FP (block_fp hu) hv

theorem table_fp {f : W → Bool} (hf : Polytime id encodeBool f) (hu : u ∈ FP) (hy : Numbers y) :
    FPPred fun z => f (packed (u z) (y z)) := by
  obtain ⟨g,hg,eq⟩ := extend hf
  have hw : (fun z => packed (u z) (y z)) ∈ FP :=
    pair_time hu (pair_time (hy 0).mem_FP (pair_time (hy 1).mem_FP (hy 2).mem_FP))
  apply FPPred.of_flag
  exact mem_FP_of_eq (mem_FP_comp hw hg) (fun _ => eq _)

theorem evaluate_fp {src : W → W} (src_fp : src ∈ FP) {M : Entries K} (h : Accessible M)
    {f : W → Bool} (hf : Polytime id encodeBool f) : Fast (evaluateAt src M f) := by
  have d := dim_fp.comp src_fp
  have k := bound_fp.comp src_fp
  unfold evaluateAt
  apply triple_fp k
  intro u x hu hx
  apply Fast.bin (·*·)
  · apply sub_fp (d.comp hu) (k.comp hu) hx
    intro v y hv hy
    exact Fast.ite (table_fp hf (mem_FP_comp (mem_FP_comp hv hu) src_fp) hy)
      (Fast.const 1) (Fast.const 0)
  · apply sub_fp (d.comp hu) (k.comp hu) hx
    intro v y hv hy
    exact columns_fp h (mem_FP_comp hv hu) (d.comp (mem_FP_comp hv hu)) (hx.comp hv) hy

/--
---
conclusion: Lax641446.ClauseTableWriters.machine
---
Read the address width and loop over three address numbers. Test
containment by bounded bit comparisons. The finite-field loops
compute the coefficients and the column sums and products from
the Boolean table and matrix entries. The numbered formula proves
that the final value equals the public interpolation.
-/
theorem machine {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : K ≃ Fin q) (src : BitString → BitString) (source : Polytime id id src)
    (M : Entries K) (access : ∀ i j, Polytime indexCode (code e)
      (fun p => M p.1.1 i j p.1.2 p.2)) (a : Pattern) :
    ∃ v : BitString → K, Polytime id (code e) v ∧
      ∀ z F, src z = encodeFormula F →
      v z = publicTable F (address F) a (matrix M z (width F)) := by
  obtain ⟨f,hf,eval⟩ := Lax641446.ClauseNumbering.compute a
  obtain ⟨g,hg,eq⟩ := extend source
  have s : src ∈ FP := mem_FP_of_eq hg eq
  refine ⟨evaluateAt src M f,(evaluate_fp s (access_fp e M access) hf).write e,?_⟩
  intro z F hz
  exact (agrees src M f z F hz).trans (eval F K _)

end
end Lax641446Proofs.ClauseTableWriters
