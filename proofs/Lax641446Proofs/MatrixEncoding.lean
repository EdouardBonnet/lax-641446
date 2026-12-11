import Lax641446.MatrixEncoding
import Lax323828Proofs.RegisteredBridge.TM2Functions
import Lax323828Proofs.RegisteredBridge.MultitapeTransducer
import Lax323828Proofs.PCPFoundation.Classes.P.NatCodes
import Lax323828Proofs.PCPFoundation.Classes.P.Range
import Mathlib.Tactic

namespace Lax641446Proofs.MatrixEncoding
open Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax323828Proofs.RegisteredBridge Turing FiniteEncoding StackEncoding
set_option backward.isDefEq.respectTransparency false
variable {α β : Type} {ea : α → BitString} {eb : β → BitString} {f : α → β}

theorem extend (h : Polytime ea eb f) : ∃ g : BitString → BitString, g ∈ FP ∧ ∀ a, g (ea a)=eb (f a) := by
  classical
  obtain ⟨M,finite⟩ := h
  let : Fintype M.tm.K := M.tm.kFin
  let : Fintype M.tm.Λ := M.tm.ΛFin
  let : Fintype M.tm.σ := M.tm.σFin
  let (k : M.tm.K) : Fintype (M.tm.Γ k) := Fintype.ofFinite (M.tm.Γ k)
  obtain ⟨ruler,hr,len⟩ := Cobham.exists_ruler M.time
  have run := compile_run M.tm.m (fun z => initList M.tm (z.map M.inputAlphabet.symm)) ruler
    (init_encode_mem_FP M.tm M.inputAlphabet.symm) hr (init_stack_length M.tm M.inputAlphabet.symm)
  have out := mem_FP_comp run (mem_FP_comp (stack_mem_FP M.tm.k₁) (unpack_mem_FP M.outputAlphabet))
  refine ⟨_,out,fun a => ?_⟩
  have exec := M.outputsFun a
  have final : (totalStep M.tm.m)^[(ruler (ea a)).length]
      (initList M.tm ((ea a).map M.inputAlphabet.symm))=haltList M.tm ((eb (f a)).map M.outputAlphabet.symm) :=
    total_run_after_halt M.tm.m exec.evals_in_steps rfl (exec.steps_le_m.trans (len (ea a)))
  dsimp only [Function.comp_apply]
  rw [final,stack_encode,unpack_packets]
  simp [haltList,List.map_map]

theorem realize (ea : α → BitString) (eb : β → BitString) (f : α → β)
    (g : BitString → BitString) (run : g ∈ FP) (spec : ∀ a, g (ea a)=eb (f a)) : Polytime ea eb f := by
  obtain ⟨M⟩ := FP_registered_computer run
  obtain ⟨N,_,finite⟩ := FiniteAlphabet.binary_computer M
  refine ⟨{ tm := N.tm
            inputAlphabet := N.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := N.time
            outputsFun := ?_ },finite⟩
  intro a
  rw [←spec a]
  exact N.outputsFun (ea a)

theorem unary_of_machine {f : BitString → ℕ} (hf : Polytime id unary f) : UnaryFn f := by
  obtain ⟨g,m,ok⟩ := extend hf
  exact (UnaryFn.length m).of_eq fun z => by simpa [unary] using congrArg List.length (ok z)

theorem machine_of_unary {f : BitString → ℕ} (hf : UnaryFn f) : Polytime id unary f :=
  realize _ _ _ _ hf.mem_FP (fun _ => rfl)

theorem block_fp {f : BitString → BitString} (hf : f∈FP) : (fun z => block (f z))∈FP :=
  Cobham.appendFn_mem_FP (UnaryFn.length hf).mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hf)

private theorem encodeNat_bits (n : ℕ) : Computability.encodeNat n = n.bits := by
  have pos (p : PosNum) : Computability.encodePosNum p = (p : ℕ).bits := by
    induction p with
    | one => rfl
    | bit0 p ih => simpa [Computability.encodePosNum,PosNum.cast_bit0,← two_mul,Nat.bit0_bits _ (PosNum.cast_pos p).ne'] using congrArg (false :: ·) ih
    | bit1 p ih => simpa [Computability.encodePosNum,PosNum.cast_bit1,← two_mul,Nat.bit1_bits] using congrArg (true :: ·) ih
  have num (p : Num) : Computability.encodeNum p = (p : ℕ).bits := by
    cases p with
    | zero => rfl
    | pos p => exact pos p
  simpa [Computability.encodeNat,Num.to_of_nat] using num (n : Num)

theorem nat_fp {f : BitString → ℕ} (hf : UnaryFn f) : (fun z => encodeNat (f z))∈FP := by
  simpa only [encodeNat,encodeNat_bits] using (block_fp (bits_mem_FP hf))

private theorem gcd_search (n d : ℕ) :
    (Finset.range (n+d+1)).sup (fun i => if n%i=0 ∧ d%i=0 then i else 0)=n.gcd d := by
  by_cases zero : n+d=0
  · have hn : n=0 := by omega
    have hd : d=0 := by omega
    simp [hn,hd]
  have pos : 0<n.gcd d := by
    by_cases hn : 0<n
    · exact Nat.gcd_pos_of_pos_left d hn
    · exact Nat.gcd_pos_of_pos_right n (by omega)
  have le : n.gcd d≤n+d := by
    rcases n with _|n
    · simp
    · exact (Nat.gcd_le_left d (Nat.succ_pos n)).trans (Nat.le_add_right _ _)
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    split
    next divs => exact Nat.le_of_dvd pos (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero divs.1) (Nat.dvd_of_mod_eq_zero divs.2))
    next => exact Nat.zero_le _
  · have mem : n.gcd d∈Finset.range (n+d+1) := Finset.mem_range.mpr (by omega)
    have ok := Finset.le_sup (f:=fun i => if n%i=0 ∧ d%i=0 then i else 0) mem
    rwa [if_pos ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..),Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)⟩] at ok

theorem gcd_fp {n d : BitString → ℕ} (hn : UnaryFn n) (hd : UnaryFn d) : UnaryFn (fun z => (n z).gcd (d z)) := by
  have divides := (FPPred.eq (hn.lift.mod UnaryFn.index) (UnaryFn.const 0)).and
    (FPPred.eq (hd.lift.mod UnaryFn.index) (UnaryFn.const 0))
  have g := ((hn.add hd).add (UnaryFn.const 1)).bmax (UnaryFn.ite divides UnaryFn.index (UnaryFn.const 0))
  exact g.of_eq fun z => by simpa only [pairFst_pair,pairSnd_pair,List.length_replicate] using gcd_search (n z) (d z)

private theorem rat_bits (n d : ℕ) :
    encodeRat ((n:ℚ)/d)=false::(encodeNat (if d=0 then 0 else n/(d.gcd n))++encodeNat (if d=0 then 1 else d/(d.gcd n))) := by
  have eq : (n:ℚ)/d=mkRat (n:ℤ) d := by simpa using (Rat.mkRat_eq_div (n:ℤ) d).symm
  rw [eq]
  unfold encodeRat
  by_cases z : d=0
  · simp [z]
  · simp only [Rat.num_mkRat,Rat.den_mkRat,if_neg z,Int.natAbs_natCast,Int.ofNat_ediv_ofNat]
    simp [Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)]

theorem fraction_fp {n d : BitString → ℕ} (hn : UnaryFn n) (hd : UnaryFn d) : (fun z => encodeRat ((n z:ℚ)/d z))∈FP := by
  have g := gcd_fp hd hn
  have zero := FPPred.eq hd (UnaryFn.const 0)
  have a := nat_fp (UnaryFn.ite zero (UnaryFn.const 0) (hn.div g))
  have b := nat_fp (UnaryFn.ite zero (UnaryFn.const 1) (hd.div g))
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (Cobham.appendFn_mem_FP a b)) (fun z => (rat_bits _ _).symm)

/--
---
conclusion: Lax641446.MatrixEncoding.fraction
---
Find the largest common divisor by scanning the polynomially bounded
unary operands. Divide both operands by it and convert the reduced
numbers to binary with their length prefixes. A zero denominator gives
the Lean rational 0 and is encoded by numerator 0 and denominator 1.
-/
theorem fraction (n d : BitString → ℕ) (hn : Polytime id unary n) (hd : Polytime id unary d) :
    Polytime id encodeRat (fun z => (n z:ℚ)/d z) :=
  realize _ _ _ _ (fraction_fp (unary_of_machine hn) (unary_of_machine hd)) (fun _ => rfl)

private theorem range_flat {n : ℕ} {A : Type} (f : ℕ → List A) :
    (List.range n).flatMap f=(List.finRange n).flatMap (fun i => f i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.finRange_succ_last,List.flatMap_append,List.flatMap_append,List.flatMap_map]
    simpa using congrArg (· ++ f n) ih

def indexed (p : BitString × ℕ) : BitString := encodePair (p.1,unary p.2)

private theorem pair_fp {f g : BitString → BitString} (mf : f∈FP) (mg : g∈FP) : (fun z => encodePair (f z,g z))∈FP :=
  Cobham.appendFn_mem_FP (block_fp mf) mg

theorem call1 {f : BitString × ℕ → ℕ} (hf : Polytime indexed unary f)
    {x : BitString → BitString} (hx : x∈FP) {i : BitString → ℕ} (hi : UnaryFn i) : UnaryFn (fun z => f (x z,i z)) := by
  obtain ⟨g,hg,eq⟩ := extend hf
  have code := pair_fp hx hi.mem_FP
  exact (UnaryFn.length (mem_FP_comp code hg)).of_eq (fun z => by
    simpa only [Function.comp_apply,indexed,unary,List.length_replicate] using congrArg List.length (eq (x z,i z)))

theorem call2 {f : (BitString × ℕ) × ℕ → ℕ} (hf : Polytime indexCode unary f)
    {x : BitString → BitString} (hx : x∈FP) {i j : BitString → ℕ} (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun z => f ((x z,i z),j z)) := by
  obtain ⟨g,hg,eq⟩ := extend hf
  have code := pair_fp (pair_fp hx hi.mem_FP) hj.mem_FP
  exact (UnaryFn.length (mem_FP_comp code hg)).of_eq (fun z => by
    simpa only [Function.comp_apply,indexCode,unary,List.length_replicate] using congrArg List.length (eq ((x z,i z),j z)))

theorem matrix_fp {α : Type} (ea : α → BitString) (I : α → Instance) (D : Lax641446.MatrixEncoding.Data)
    (hn : UnaryFn D.order)
    (numerator : UnaryFn (fun z => D.numerator ((pairFst (pairFst z),(pairSnd (pairFst z)).length),(pairSnd z).length)))
    (hd : UnaryFn D.denominator) (htNum : UnaryFn D.thresholdNum) (htDen : UnaryFn D.thresholdDen)
    (size : ∀ x, D.order (ea x)=(I x).graph.n)
    (entry : ∀ x (i j : Fin (I x).graph.n), (D.numerator ((ea x,i),j):ℚ)/D.denominator (ea x)=(I x).graph.capacity i j)
    (threshold : ∀ x, (D.thresholdNum (ea x):ℚ)/D.thresholdDen (ea x)=(I x).threshold) :
    Polytime ea encodeGraph (fun x => (I x).graph) ∧ Polytime ea encodeInstance I := by
  let count := D.order
  let cell (z : BitString) := encodeRat ((D.numerator ((pairFst (pairFst z),(pairSnd (pairFst z)).length),(pairSnd z).length):ℚ)/
    D.denominator (pairFst (pairFst z)))
  let row (z : BitString) := (List.range (count (pairFst z))).flatMap (fun j => cell (pair z (unary j)))
  let matrixBits (z : BitString) := (List.range (count z)).flatMap (fun i => row (pair z (unary i)))
  let graph (z : BitString) := encodeNat (count z)++matrixBits z
  have first := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hc : cell∈FP := fraction_fp numerator (hd.comp first)
  have hr : row∈FP := by simpa only [row,unary,List.length_replicate] using flatMap_range_mem_FP hc (hn.comp pairFst_mem_FP).mem_FP
  have hM : matrixBits∈FP := by simpa only [matrixBits,unary,List.length_replicate] using flatMap_range_mem_FP hr hn.mem_FP
  have hg : graph∈FP := Cobham.appendFn_mem_FP (nat_fp hn) hM
  have spec (x) : graph (ea x)=encodeGraph (I x).graph := by
    simp only [graph,matrixBits,row,cell,unary,count,pairFst_pair,pairSnd_pair,List.length_replicate,size,encodeGraph]
    apply congrArg (encodeNat (I x).graph.n ++ ·)
    rw [range_flat]
    apply congrArg (List.flatMap · (List.finRange (I x).graph.n))
    funext i
    rw [range_flat]
    apply congrArg (List.flatMap · (List.finRange (I x).graph.n))
    funext j
    exact congrArg encodeRat (entry x i j)
  have th := fraction_fp htNum htDen
  exact ⟨realize _ _ _ graph hg spec,realize _ _ _ _ (Cobham.appendFn_mem_FP (block_fp hg) th)
    (fun x => by change block (graph (ea x))++_=_; rw [spec,threshold]; rfl)⟩

/--
---
conclusion: Lax641446.MatrixEncoding.matrix
---
Compile two nested loops over the vertex order. Each iteration encodes
the indexed numerator and the common denominator as a reduced rational.
The loops enumerate the full matrix in vertex order. Add the order
header and, for an instance, the graph block and the rational threshold.
The stack-machine compiler gives finite alphabets for all stacks.
-/
theorem matrix {α : Type} (ea : α → BitString) (I : α → Instance) (D : Lax641446.MatrixEncoding.Data) (hd : Algorithms D)
    (size : ∀ x, D.order (ea x)=(I x).graph.n)
    (entry : ∀ x (i j : Fin (I x).graph.n), (D.numerator ((ea x,i),j):ℚ)/D.denominator (ea x)=(I x).graph.capacity i j)
    (threshold : ∀ x, (D.thresholdNum (ea x):ℚ)/D.thresholdDen (ea x)=(I x).threshold) :
    Polytime ea encodeGraph (fun x => (I x).graph) ∧ Polytime ea encodeInstance I := by
  apply matrix_fp ea I D (unary_of_machine hd.order) _ (unary_of_machine hd.denominator)
    (unary_of_machine hd.thresholdNum) (unary_of_machine hd.thresholdDen) size entry threshold
  exact call2 hd.numerator (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)) UnaryFn.index
end Lax641446Proofs.MatrixEncoding
