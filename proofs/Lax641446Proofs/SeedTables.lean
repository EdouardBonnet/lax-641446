import Lax641446.SeedTables
import Lax641446Proofs.TableWriters
import Lax641446Proofs.RationalTables

namespace Lax641446Proofs.SeedTables
open Lax641446.IntegerReplication Lax641446.RationalTables Lax641446.TableWriters Lax641446.ReplicatedMatrix
open Lax641446.GapReduction Lax641446.ScoreTables Lax641446.MatrixEncoding Lax641446.CompiledInstances Lax641446.SeedTables
open Lax641446Proofs.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity Lax323828Proofs.RegisteredBridge
set_option backward.isDefEq.respectTransparency false

/--
---
conclusion: Lax641446.SeedTables.rounded
---
Each local entry has the experiment's rounding denominator. Each seed
has the common probability denominator. Factor these two denominators
out of the sums and sum the integer contributions to the requested key.
-/
theorem rounded {k : ℕ} {p : ℕ} {up : Bool} {X : Experiment k} {S : Seeds} {M : Menu}
    (h : Presents S M X p up) (i : Fin k) :
    (if up then X.upper p i else X.lower p i)=(S.accumulate M i:ℚ)/S.divisor M p := by
  let D := X.denominator p
  have eq : (if up then X.upper p i else X.lower p i)=push X.seed (fun s j =>
      (roundedEntry up D (X.entry (X.pattern s) j):ℚ)/D) X.key i := by cases up <;> rfl
  rw [eq]
  have inner (s : Fin X.seeds) :
      (∑ j : Fin X.slots, if X.key s j=i then (roundedEntry up D (X.entry (X.pattern s) j):ℚ)/D else 0)=
      ((∑ j ∈ Finset.range M.slots, if S.key s j=i.val then M.entry (S.pattern s) j else 0:ℕ):ℚ)/D := by
    rw [h.slots,←Fin.sum_univ_eq_sum_range,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [h.keys,h.entries]
    by_cases same : X.key s j=i <;> simp [same,Fin.val_inj, D]
  rw [push,Seeds.accumulate,h.count,←Fin.sum_univ_eq_sum_range,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  rw [inner,h.weights,div_mul_div_comm,Nat.cast_mul]
  congr 2
  simp only [D,Experiment.denominator,Seeds.divisor,h.slots,Nat.cast_mul]

private theorem describe (T : Tables) (κ : ℕ) (d c : Menu) (S U : Seeds)
    (hd : Presents S d T.demand (10^6) false) (hc : Presents U c T.comparison 1 true) :
    Describes (weights d c S U T.keys (T.multiplier κ)) (input T κ) := by
  let R := weights d c S U T.keys (T.multiplier κ)
  have dem (i : Fin T.keys) : T.demand.lower (10^6) i=(S.accumulate d i:ℚ)/S.divisor d (10^6) := Lax641446.SeedTables.rounded hd i
  have comp (i : Fin (T.keys*T.keys)) : T.comparison.upper 1 i=(U.accumulate c i:ℚ)/U.divisor c 1 := Lax641446.SeedTables.rounded hc i
  have den : 0<S.divisor d (10^6) := Nat.mul_pos hd.positive (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have total : (∑ i, T.demand.lower (10^6) i)=(R.mass:ℚ)/S.divisor d (10^6) := by
    simp only [dem,←Finset.sum_div,Table.mass,R,weights,Nat.cast_sum]
    rw [←Fin.sum_univ_eq_sum_range (fun i => (S.accumulate d i:ℚ))]
  have positive : 0<(∑ i, T.demand.lower (10^6) i) := by
    have bound := (Lax641446.RationalTables.bounds T.demand (10^6) (by decide)).2.1
    rw [T.norm] at bound
    unfold Lax641446.FiniteWeights.total at bound
    have pos : (0:ℝ)<∑ i : Fin T.keys,(T.demand.lower (10^6) i:ℝ) := by norm_num at bound ⊢; linarith
    exact_mod_cast pos
  have mpos : 0<R.mass := by
    by_contra! hz
    rw [total,show R.mass=0 by omega,Nat.cast_zero,zero_div] at positive
    exact lt_irrefl _ positive
  refine ⟨rfl,rfl,mpos,Nat.mul_pos hc.positive (Nat.mul_pos Nat.one_pos (Nat.succ_pos _)),?_,?_⟩
  · intro i
    change T.demand.lower (10^6) i/(∑ j,T.demand.lower (10^6) j)=_
    rw [dem,total]
    change _=(S.accumulate d i:ℚ)/R.mass
    field_simp [show (S.divisor d (10^6):ℚ)≠0 by exact_mod_cast den.ne',show (R.mass:ℚ)≠0 by exact_mod_cast mpos.ne']
  · intro i j
    change T.upper i j=_
    unfold Tables.upper Tables.combine
    by_cases same : i=j
    · subst j; simp [weights]
    · simp only [same,if_false,comp,weights,Fin.val_inj,Nat.cast_add,add_div]
      rfl

private theorem take_fp {n : BitString → ℕ} {f : BitString → BitString} (hn : UnaryFn n) (hf : f ∈ FP) :
    (fun z => (f z).take (n z)) ∈ FP := by
  simpa only [List.length_replicate] using Cobham.takeLenFn_mem_FP hn.mem_FP hf

private theorem drop_fp {n : BitString → ℕ} {f : BitString → BitString} (hn : UnaryFn n) (hf : f ∈ FP) :
    (fun z => (f z).drop (n z)) ∈ FP := by
  apply CobhamFP_subset_FP
  change Cobham (fun v : Fin 1 → BitString => (f (v 0)).drop (n (v 0)))
  simpa only [List.length_replicate] using Cobham.dropFn (FP_subset_CobhamFP hn.mem_FP) (FP_subset_CobhamFP hf)

private def header (z : BitString) := (runTrue z z.length).length

private theorem header_fp : UnaryFn header := by
  apply UnaryFn.length
  apply CobhamFP_subset_FP
  exact Cobham.runTrueFn (FP_subset_CobhamFP id_mem_FP) (FP_subset_CobhamFP id_mem_FP)

private theorem header_block (x t : BitString) : header (block x ++ t) = x.length := by
  unfold header
  rw [runTrue_length (n := x.length)]
  · simp [block]
  · intro i hi
    rw [block,List.append_assoc,bitOf_append_left (by simpa using hi),bitOf_eq_getElem (by simpa using hi)]
    simp
  · rw [block,List.append_assoc,bitOf_append_right (by simp)]
    simp [bitOf]

private def payload (z : BitString) := (z.drop (header z+1)).take (header z)

private theorem payload_fp : payload ∈ FP :=
  take_fp header_fp (drop_fp (header_fp.add (UnaryFn.const 1)) id_mem_FP)

private theorem payload_block (x t : BitString) : payload (block x ++ t) = x := by
  rw [payload,header_block]
  simp [block,List.append_assoc,List.drop_append]

private def popBlock (z : BitString) := z.drop (2*header z+1)

private theorem popBlock_fp : popBlock ∈ FP :=
  drop_fp (((UnaryFn.const 2).mul header_fp).add (UnaryFn.const 1)) id_mem_FP

private theorem popBlock_block (x t : BitString) : popBlock (block x ++ t) = t := by
  rw [popBlock,header_block]
  have len : (block x).length = 2*x.length+1 := by simp [block]; omega
  rw [← len,List.drop_left]

theorem indexed_one {f : BitString × ℕ → ℕ}
    (run : ∀ {x : BitString → BitString} {i : BitString → ℕ}, x∈FP → UnaryFn i → UnaryFn (fun z => f (x z,i z))) :
    Polytime oneIndex unary f :=
  realize _ _ _ _ (run payload_fp (UnaryFn.length popBlock_fp)).mem_FP (fun p => by
    simp only [oneIndex,encodePair,payload_block,popBlock_block,unary,List.length_replicate])

theorem indexed_two {f : (BitString × ℕ) × ℕ → ℕ}
    (run : ∀ {x : BitString → BitString} {i j : BitString → ℕ}, x∈FP → UnaryFn i → UnaryFn j →
      UnaryFn (fun z => f ((x z,i z),j z))) : Polytime indexCode unary f :=
  realize _ _ _ _ (run (mem_FP_comp payload_fp payload_fp)
    (UnaryFn.length (mem_FP_comp payload_fp popBlock_fp)) (UnaryFn.length popBlock_fp)).mem_FP (fun p => by
      simp only [indexCode,encodePair,Function.comp_apply,payload_block,popBlock_block,unary,List.length_replicate])

private theorem finite_sum {ι : Type} (A : Finset ι) (f : ι → BitString → ℕ) (run : ∀ i, UnaryFn (f i)) :
    UnaryFn (fun z => ∑ i∈A,f i z) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (UnaryFn.const 0)
  | insert a A nh ih => simpa only [Finset.sum_insert nh] using (run a).add ih

private theorem entry_fp (M : Menu) {p j : BitString → ℕ} (hp : UnaryFn p) (hj : UnaryFn j) :
    UnaryFn (fun z => M.entry (p z) (j z)) :=
  finite_sum _ _ (fun a => finite_sum _ _ (fun v => UnaryFn.ite
    ((FPPred.eq hp (UnaryFn.const a.val)).and (FPPred.eq hj (UnaryFn.const v.val)))
    (UnaryFn.const (M.cell a v)) (UnaryFn.const 0)))

private theorem accumulate_fp {S : BitString → Seeds} (M : Menu) (run : Programs S)
    {x : BitString → BitString} {i : BitString → ℕ} (hx : x∈FP) (hi : UnaryFn i) :
    UnaryFn (fun z => (S (x z)).accumulate M (i z)) := by
  have reads := mem_FP_comp pairFst_mem_FP hx
  have pattern := call1 run.pattern reads UnaryFn.index
  have weight := call1 run.weight reads UnaryFn.index
  have key := call2 run.key (mem_FP_comp pairFst_mem_FP reads) UnaryFn.index.lift UnaryFn.index
  have cell :=  UnaryFn.ite (FPPred.eq key hi.lift.lift) (entry_fp M pattern.lift UnaryFn.index) (UnaryFn.const 0)
  have sum := ((unary_of_machine run.count).comp hx).sum (weight.mul ((UnaryFn.const M.slots).sum cell))
  exact sum.of_eq fun z => by simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,Seeds.accumulate]

/--
---
conclusion: Lax641446.SeedTables.writers
---
Compile two bounded loops over seeds and slots. The program reads the
pattern, looks up its fixed integer mass and tests whether the slot
has the requested key. Pairing the two opposite indices symmetrizes
the comparison table, with zero on the diagonal. The demand total is
positive by the rounding estimate, so normalization gives exactly the
integer description needed by the replication writer.
-/
theorem writers (T : Formula → Tables) (κ : ℕ) (d c : Menu) (S U : BitString → Seeds) (keys mult : BitString → ℕ)
    (ds : Programs S) (cs : Programs U) (keysRun : Polytime id unary keys) (multRun : Polytime id unary mult)
    (sizes : ∀ F, keys (encodeFormula F)=(T F).keys ∧ mult (encodeFormula F)=(T F).multiplier κ)
    (demand : ∀ F, Presents (S (encodeFormula F)) d (T F).demand (10^6) false)
    (comparison : ∀ F, Presents (U (encodeFormula F)) c (T F).comparison 1 true) : Writers (fun F => (T F).core κ) := by
  let R (z : BitString) := weights d c (S z) (U z) (keys z) (mult z)
  apply Lax641446.TableWriters.writers T κ R
  · refine ⟨keysRun,multRun,machine_of_unary ((unary_of_machine cs.denominator).mul (UnaryFn.const (1*(c.slots+1)))),?_,?_⟩
    · exact indexed_one (fun hx hi => accumulate_fp d ds hx hi)
    · apply indexed_two
      intro x i j hx hi hj
      have n := (unary_of_machine keysRun).comp hx
      have a := accumulate_fp c cs hx (hj.add (n.mul hi))
      have b := accumulate_fp c cs hx (hi.add (n.mul hj))
      exact UnaryFn.ite (FPPred.eq hi hj) (UnaryFn.const 0) (a.add b)
  · intro F
    dsimp only [R]
    rw [(sizes F).1,(sizes F).2]
    exact describe _ _ d c _ _ (demand F) (comparison F)
end Lax641446Proofs.SeedTables
