import Lax641446.TowerParameterWriters
import Lax641446Proofs.TowerFormulaSize
import Lax641446Proofs.MatrixEncoding
import Mathlib.Tactic

namespace Lax641446Proofs.TowerParameterWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerParameterWriters
open Lax641446.TowerMatrixSize Lax641446.TowerMatrixCode
open Lax641446.TowerGroundMatrix hiding block
open Lax641446.TowerFormulaSize Lax641446.TowerExpressionSize Lax641446.TowerMonomialBounds
open Lax641446Proofs.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax323828Proofs.RegisteredBridge

-- The unary prefix is shared with the graph encoding.
theorem take_fp {n : BitString → ℕ} {f : BitString → BitString} (hn : UnaryFn n) (hf : f ∈ FP) :
    (fun z => (f z).take (n z)) ∈ FP := by
  simpa only [List.length_replicate] using Cobham.takeLenFn_mem_FP hn.mem_FP hf

theorem drop_fp {n : BitString → ℕ} {f : BitString → BitString} (hn : UnaryFn n) (hf : f ∈ FP) :
    (fun z => (f z).drop (n z)) ∈ FP := by
  apply CobhamFP_subset_FP
  change Cobham (fun v : Fin 1 → BitString => (f (v 0)).drop (n (v 0)))
  simpa only [List.length_replicate] using Cobham.dropFn (FP_subset_CobhamFP hn.mem_FP) (FP_subset_CobhamFP hf)
def prefixSize (z : BitString) := (runTrue z z.length).length

theorem prefixSize_fp : UnaryFn prefixSize := by
  apply UnaryFn.length
  apply CobhamFP_subset_FP
  exact Cobham.runTrueFn (FP_subset_CobhamFP id_mem_FP) (FP_subset_CobhamFP id_mem_FP)

theorem prefixSize_block (x t : BitString) : prefixSize (block x ++ t) = x.length := by
  unfold prefixSize
  rw [runTrue_length (n := x.length)]
  · simp [block]
  · intro i hi
    rw [block,List.append_assoc,bitOf_append_left (by simpa using hi),bitOf_eq_getElem (by simpa using hi)]
    simp
  · rw [block,List.append_assoc,bitOf_append_right (by simp)]
    simp [bitOf]

def payload (z : BitString) := (z.drop (prefixSize z+1)).take (prefixSize z)

theorem payload_fp : payload ∈ FP :=
  take_fp prefixSize_fp (drop_fp (prefixSize_fp.add (UnaryFn.const 1)) id_mem_FP)

theorem payload_block (x t : BitString) : payload (block x ++ t) = x := by
  rw [payload,prefixSize_block]
  simp [block,List.append_assoc,List.drop_append]

def Machine (f : Formula → ℕ) :=
  ∃ g : BitString → ℕ, UnaryFn g ∧ ∀ F, g (encodeFormula F)=f F

variable {f g b : Formula → ℕ}

theorem Machine.read (m : Machine f) : Reads f := by
  obtain ⟨u,hu,h⟩ := m
  exact realize _ _ _ _ hu.mem_FP fun F => congrArg unary (h F)

theorem Machine.const (c : ℕ) : Machine (fun _ => c) :=
  ⟨_,UnaryFn.const c,fun _ => rfl⟩

theorem Machine.bin (op : ℕ → ℕ → ℕ)
    (ok : ∀ {u v : BitString → ℕ}, UnaryFn u → UnaryFn v → UnaryFn (fun z => op (u z) (v z)))
    (hf : Machine f) (hg : Machine g) : Machine fun F => op (f F) (g F) := by
  obtain ⟨u,hu,a⟩ := hf
  obtain ⟨v,hv,b⟩ := hg
  exact ⟨_,ok hu hv,fun F => congrArg₂ op (a F) (b F)⟩

theorem Machine.add (hf : Machine f) (hg : Machine g) : Machine fun F => f F+g F :=
  bin (·+·) UnaryFn.add hf hg

theorem Machine.mul (hf : Machine f) (hg : Machine g) : Machine fun F => f F*g F :=
  bin (·*·) UnaryFn.mul hf hg

theorem Machine.sub (hf : Machine f) (hg : Machine g) : Machine fun F => f F-g F :=
  bin (·-·) UnaryFn.sub hf hg

theorem Machine.pow (hf : Machine f) (k : ℕ) : Machine fun F => f F^k := by
  induction k with
  | zero => simpa only [pow_zero] using Machine.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Machine.power (hf : Machine f) (hg : Machine g) (hb : Machine b)
    (bound : ∀ F, f F ^ g F ≤ b F) : Machine fun F => f F^g F := by
  obtain ⟨u,hu,a⟩ := hf
  obtain ⟨v,hv,d⟩ := hg
  obtain ⟨w,hw,e⟩ := hb
  refine ⟨_,hu.powMin hv hw,fun F => ?_⟩
  simp only [a,d,e,min_eq_left (bound F)]

theorem clauses : Machine List.length := by
  refine ⟨_,UnaryFn.fromBitsLE_min payload_fp (UnaryFn.length id_mem_FP),fun F => ?_⟩
  have len (G : Formula) : G.length ≤ (G.flatMap Clause.encode).length := by
    induction G with
    | nil => simp
    | cons c t ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      have pos : 1 ≤ c.encode.length := by simp [Clause.encode,Literal.encode]
      omega
  have h : F.length ≤ (encodeFormula F).length := by
    unfold encodeFormula
    rw [List.length_append]
    exact (len F).trans (Nat.le_add_left _ _)
  change min (BinaryNat.fromBitsLE (payload (encodeFormula F))) (encodeFormula F).length=F.length
  have eq : payload (encodeFormula F)=F.length.bits := by
    rw [encodeFormula,encodeNat,payload_block,encodeNat_bits]
  rw [eq,BinaryNat.fromBitsLE_bits,min_eq_left h]

theorem addressWidth : Machine Lax641446.FormulaAddresses.width := by
  have v := ((Machine.const 3).mul clauses).add (Machine.const 1)
  have m := Machine.bin Nat.log UnaryFn.log (Machine.const 2) v
  change Machine (fun F => (3*F.length+1).log2+1)
  simpa only [Nat.log2_eq_log_two] using m.add (Machine.const 1)

/--
---
conclusion: Lax641446.TowerParameterWriters.header
---
Take the first payload and decode it as a binary numeral capped by
input length. Every clause contributes at least one bit, so the cap
is exact. Compute the address width with an integer logarithm.
-/
theorem header : Reads List.length ∧ Reads Lax641446.FormulaAddresses.width :=
  ⟨clauses.read,addressWidth.read⟩

theorem machineLevel (r : ℕ) : Machine (atLevel r id) :=
  Machine.bin Nat.clog UnaryFn.clog (Machine.const r) addressWidth

theorem machineDegree (r : ℕ) (hr : 2≤r) : Machine (atLevel r (fun n => r^n)) := by
  apply (Machine.const r).power (machineLevel r) ((Machine.const r).mul addressWidth)
  intro F
  let d := Lax641446.FormulaAddresses.width F
  have hd : 0<d := (Lax641446.FormulaAddresses.size F).1
  change r^(Nat.clog r d) ≤ r*d
  cases hn : Nat.clog r d with
  | zero => rw [pow_zero]; exact (show 1≤r by omega).trans (Nat.le_mul_of_pos_right r hd)
  | succ h =>
    have previous : h<Nat.clog r d := by omega
    rw [pow_succ,Nat.mul_comm r d]
    exact Nat.mul_le_mul_right r (Nat.pow_lt_of_lt_clog previous).le

/--
---
conclusion: Lax641446.TowerParameterWriters.parameters
---
Use unary arithmetic and logarithms on the decoded clause count.
For the variable powers first compute a polynomial bound from
the input length, then truncate exponentiation at that bound.
The matrix size theorem ensures the truncation is exact on formulas.
-/
theorem parameters (r q : ℕ) (hr : 2≤r) :
    Reads (atLevel r id) ∧ Reads (atLevel r (fun n => r^n)) ∧
    Reads (atLevel r (bound r)) ∧ Reads (atLevel r (dimension r)) ∧
    Reads (atLevel r (fun n => steps r n q)) ∧ Reads (atLevel r (fun n => q^(steps r n q))) ∧
    Reads (atLevel r (fun n => 2^(charge r q*r^n))) ∧
    Reads (atLevel r (fun n => columnHeight r n q)) ∧
    Reads (atLevel r (fun n => rowCount r n q)) ∧ Reads (atLevel r (cost r q)) := by
  have c := Machine.const
  have n := machineLevel r
  have N := machineDegree r hr
  have len : Machine formulaSize := ⟨List.length,unaryLength_mem_FP,fun _ => rfl⟩
  obtain ⟨k,hk⟩ := Lax641446.TowerFormulaSize.polynomial r q hr
  have cap := ((c 2).mul (((c 3).mul len).add (c 1))).pow k
  have H : Machine (atLevel r (bound r)) := by
    have shift := ((n.add (c 2)).mul (c r)).mul (N.pow 2)
    exact ((((c 2).mul N).sub (c 1)).mul shift).add (c (r+1))
  have W := ((c (r+1)).mul H).add (c 1)
  have dim : Machine (atLevel r (dimension r)) := N.mul W
  have ex : Machine (atLevel r (exponent r)) := by
    have hx := (n.mul (c r)).mul (N.mul (c r))
    convert hx using 1
    funext F
    simp [atLevel,exponent,pow_succ]
  have allowance := (N.sub (c 1)).mul ex
  have limit := N.mul (allowance.add ex)
  have l : Machine (atLevel r (fun n => steps r n q)) :=
    (Machine.bin Nat.log UnaryFn.log (c q) (limit.add (c 1))).add (c 1)
  have Q : Machine (atLevel r (fun n => q^(steps r n q))) := by
    apply (c q).power l cap
    intro F
    apply le_trans _ (hk F)
    dsimp only [atLevel,cost]
    have hn := Nat.zero_le (2^(charge r q*r^(Nat.clog r (Lax641446.FormulaAddresses.width F))))
    omega
  have T : Machine (atLevel r (fun n => 2^(charge r q*r^n))) := by
    apply (c 2).power ((c (charge r q)).mul N) cap
    intro F
    apply le_trans _ (hk F)
    dsimp only [atLevel,cost]
    omega
  have a := (c 1).add ((c 2).mul W)
  have b := (c 1).add (H.mul (c (constantHeight r)))
  have col : Machine (atLevel r (fun n => columnHeight r n q)) :=
    ((c 1).add (Q.mul (a.add b))).add (T.mul (c (constantHeight r)))
  have rows : Machine (atLevel r (fun n => rowCount r n q)) :=
    (c (1+q)).mul (N.mul ((c 1).add (dim.mul col)))
  have total : Machine (atLevel r (cost r q)) :=
    ((((T.add Q).add dim).add col).add rows).add ((c q).mul N)
  exact ⟨n.read,N.read,H.read,dim.read,l.read,Q.read,T.read,col.read,rows.read,total.read⟩

end Lax641446Proofs.TowerParameterWriters
