import Lax641446.TableWriters
import Lax641446Proofs.IntegerReplication
import Lax641446Proofs.MatrixEncoding
import Lax641446Proofs.FormulaNameWriters
import Lax641446Proofs.WriterBounds

namespace Lax641446Proofs.TableWriters
open Lax641446.GapReduction Lax641446.IntegerReplication Lax641446.ScoreTables Lax641446.TableWriters
open Lax641446.MatrixEncoding Lax641446.CompiledInstances Lax641446.ReplicatedMatrix
open Lax641446Proofs.MatrixEncoding
open Lax641446Proofs.TowerParameterWriters (payload payload_fp payload_block)
open Lax641446Proofs.FormulaNameWriters (pop pop_fp pop_block)
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax323828Proofs.RegisteredBridge
set_option backward.isDefEq.respectTransparency false

section
variable {R : BitString → Table} (read : Readers R)
include read
variable {x : BitString → BitString} {i j : BitString → ℕ}

private theorem demand_fp (hx : x∈FP) (hi : UnaryFn i) : UnaryFn (fun z => (R (x z)).demand (i z)) :=
  call1 read.demand hx hi

private theorem mass_fp (hx : x∈FP) : UnaryFn (fun z => (R (x z)).mass) := by
  have each := demand_fp read (mem_FP_comp pairFst_mem_FP hx) UnaryFn.index
  have sum := ((unary_of_machine read.keys).comp hx).sum each
  exact sum.of_eq fun z => by simp only [pairFst_pair,pairSnd_pair,Function.comp_apply,List.length_replicate,Table.mass]

private theorem count_fp (hx : x∈FP) (hi : UnaryFn i) : UnaryFn (fun z => (R (x z)).count (i z)) := by
  have w := demand_fp read hx hi
  have total := mass_fp read hx
  have product := ((unary_of_machine read.multiplier).comp hx).mul w
  exact UnaryFn.ite (FPPred.eq w (UnaryFn.const 0)) (UnaryFn.const 1)
    (((product.add total).sub (UnaryFn.const 1)).div total)

private theorem start_fp (hx : x∈FP) (hi : UnaryFn i) : UnaryFn (fun z => (R (x z)).start (i z)) := by
  have each := count_fp read (mem_FP_comp pairFst_mem_FP hx) UnaryFn.index
  exact (hi.sum each).of_eq fun z => by simp only [pairFst_pair,pairSnd_pair,Function.comp_apply,List.length_replicate,Table.start]

private theorem order_fp (hx : x∈FP) : UnaryFn (fun z => (R (x z)).order) :=
  start_fp read hx ((unary_of_machine read.keys).comp hx)

private theorem key_fp (hx : x∈FP) (hi : UnaryFn i) : UnaryFn (fun z => (R (x z)).key (i z)) := by
  have input := mem_FP_comp pairFst_mem_FP hx
  have first := start_fp read input UnaryFn.index
  have count := count_fp read input UnaryFn.index
  have valid := (FPPred.le first hi.lift).and (FPPred.lt hi.lift (first.add count))
  exact (((unary_of_machine read.keys).comp hx).find valid).of_eq (fun z => by
    simp only [pairFst_pair,pairSnd_pair,Function.comp_apply,List.length_replicate,Table.key])

private theorem slack_fp (hx : x∈FP) (hi : UnaryFn i) : UnaryFn (fun z => (R (x z)).slack (i z)) :=
  UnaryFn.ite (FPPred.eq (demand_fp read hx hi) (UnaryFn.const 0)) (count_fp read hx hi) (UnaryFn.const 0)

private theorem arc_fp (hx : x∈FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun z => (R (x z)).arc (i z) (j z)) :=
  UnaryFn.ite ((FPPred.eq hi hj).not.and (FPPred.eq (start_fp read hx (key_fp read hx hi)) hj))
    (UnaryFn.const 1) (UnaryFn.const 0)

private theorem num_fp (s : Scales) (κ : ℕ) (hx : x∈FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun z => (R (x z)).numerator s κ (i z) (j z)) := by
  have ki := key_fp read hx hi
  have kj := key_fp read hx hj
  have centers := (FPPred.eq hi (start_fp read hx ki)).and (FPPred.eq hj (start_fp read hx kj))
  have rep := UnaryFn.ite centers (UnaryFn.const 1) (UnaryFn.const 0)
  have den := (unary_of_machine read.comparisonDen).comp hx
  have order := order_fp read hx
  have mass := mass_fp read hx
  have upper := call2 read.upper hx ki kj
  have aux := ((slack_fp read hx ki).mul (demand_fp read hx kj)).add ((slack_fp read hx kj).mul (demand_fp read hx ki))
  have tether := ((UnaryFn.const (2*κ)).mul den).mul aux
  have compar := ((UnaryFn.const s.comparison).mul rep).mul (((upper.mul order).mul mass).add tether)
  have stars := ((((UnaryFn.const s.base).mul order).add (UnaryFn.const s.light)).mul den).mul mass
  exact compar.add (stars.mul ((arc_fp read hx hi hj).add (arc_fp read hx hj hi)))

end

private def scales (a b c : ℚ≥0) : Scales where
  comparison := (a:ℚ).num.natAbs*(b:ℚ).den*(c:ℚ).den
  base := (a:ℚ).den*(b:ℚ).num.natAbs*(c:ℚ).den
  light := (a:ℚ).den*(b:ℚ).den*(c:ℚ).num.natAbs
  denominator := (a:ℚ).den*(b:ℚ).den*(c:ℚ).den

private theorem abs_num (x : ℚ) (hx : 0≤x) : (x.num.natAbs:ℚ)=x*x.den := by
  have e : (x.num.natAbs:ℤ)=x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
  have p : (x.num.natAbs:ℚ)=(x.num:ℚ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) e
  exact p.trans ((div_eq_iff (by exact_mod_cast x.den_nz : (x.den:ℚ)≠0)).mp (Rat.num_div_den x))

private theorem scales_spec (a b c : ℚ≥0) :
    let s := scales a b c
    0<s.denominator ∧ (s.comparison:ℚ)/s.denominator=a ∧ (s.base:ℚ)/s.denominator=b ∧ (s.light:ℚ)/s.denominator=c := by
  have A : ((a:ℚ).den:ℚ)≠0 := by exact_mod_cast (a:ℚ).den_nz
  have B : ((b:ℚ).den:ℚ)≠0 := by exact_mod_cast (b:ℚ).den_nz
  have C : ((c:ℚ).den:ℚ)≠0 := by exact_mod_cast (c:ℚ).den_nz
  dsimp only [scales]
  refine ⟨Nat.mul_pos (Nat.mul_pos (a:ℚ).den_pos (b:ℚ).den_pos) (c:ℚ).den_pos,?_,?_,?_⟩
  all_goals simp only [Nat.cast_mul,abs_num a a.coe_nonneg,abs_num b b.coe_nonneg,abs_num c c.coe_nonneg]
  all_goals field_simp [A,B,C]

/--
---
conclusion: Lax641446.TableWriters.writers
---
Bounded sums give the normalization, population and all prefix counts.
Search the half-open intervals to find the two keys. Their integer
comparison, tether and star terms use only bounded unary arithmetic.
The rational matrix encoder writes every entry and its threshold. The
finite-stack output bound applies to the resulting instance machine.
-/
theorem writers (T : Formula → Tables) (κ : ℕ) (R : BitString → Table) (read : Readers R)
    (correct : ∀ F, Describes (R (encodeFormula F)) (input (T F) κ)) : Writers (fun F => (T F).core κ) := by
  have make (a b c : ℚ≥0) (t : ℚ) (ht : 0<t) :
      let f := fun F => instanceAt ((T F).core κ) a b c t ht
      Polytime encodeFormula encodeGraph (fun F => (f F).graph) ∧ Polytime encodeFormula encodeInstance f := by
    let s := scales a b c
    let D : Lax641446.MatrixEncoding.Data := {
      order := fun z => (R z).order
      numerator := fun p => (R p.1.1).numerator s κ p.1.2 p.2
      denominator := fun z => (R z).denominator s
      thresholdNum := fun _ => t.num.natAbs
      thresholdDen := fun z => t.den*((R z).order)^2 }
    have hn := order_fp read id_mem_FP
    have E := unary_of_machine read.comparisonDen
    have L := mass_fp read id_mem_FP
    have m : UnaryFn D.denominator := (((UnaryFn.const s.denominator).mul E).mul hn).mul L
    have thresholdDen : UnaryFn D.thresholdDen := ((UnaryFn.const t.den).mul (hn.mul hn)).of_eq (fun z => by dsimp only [D]; simp [sq])
    have spec := scales_spec a b c
    have num := num_fp read s κ (mem_FP_comp payload_fp payload_fp)
      (UnaryFn.length (mem_FP_comp payload_fp pop_fp)) (UnaryFn.length pop_fp)
    have alg : Algorithms D := by
      refine ⟨machine_of_unary hn, ?_, machine_of_unary m,
        machine_of_unary (UnaryFn.const t.num.natAbs), machine_of_unary thresholdDen⟩
      refine realize _ _ _ _ num.mem_FP fun p => ?_
      simp only [Function.comp_apply,indexCode,encodePair,payload_block,pop_block,unary,List.length_replicate]
      rfl
    refine Lax641446.MatrixEncoding.matrix encodeFormula
      (fun F => instanceAt ((T F).core κ) a b c t ht) D alg ?_ ?_ ?_
    · intro F
      exact (Lax641446.IntegerReplication.population _ (correct F)).1
    · intro F i j
      have h := Lax641446.IntegerReplication.capacity _ (correct F) s spec.1 i j
      rw [spec.2.1,spec.2.2.1,spec.2.2.2] at h
      exact h.trans (Lax641446Proofs.ReplicatedMatrix.cell (T F) κ a b c i j)
    · intro F
      change (t.num.natAbs:ℚ)/(t.den*((R (encodeFormula F)).order)^2:ℕ)=t/(((T F).blocks κ).order:ℚ)^2
      rw [(Lax641446.IntegerReplication.population _ (correct F)).1,abs_num t ht.le]
      push_cast
      have d : (t.den:ℚ)≠0 := by exact_mod_cast t.den_nz
      rw [←div_div,mul_div_cancel_right₀ t d]
  exact Lax641446.WriterBounds.writers _ (fun a b c => (make a b c 1 (by decide)).1) (fun a b c t ht => (make a b c t ht).2)
end Lax641446Proofs.TableWriters
