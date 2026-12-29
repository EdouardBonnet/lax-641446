import Lax641446.SamplerSums
import Lax641446Proofs.ComparisonWriters
import Lax641446Proofs.ComparisonTemplates

namespace Lax641446Proofs.SamplerSums
open MeasureTheory Lax641446.GapReduction Lax641446.ComparisonTemplates Lax641446.ComparisonWriters
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax641446Proofs.ComparisonTemplates Lax641446.TableWriters Lax641446.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {t a R m b : ℕ}

private def start (n : Fin t → ℕ) (i : Fin t) := ∑ j : Fin i.val, n (j.castLE i.isLt.le)

private def fetch (n : Fin t → ℕ) (f : Fin t → ℕ → ℕ) (s : ℕ) :=
  ∑ i, ∑ j ∈ Finset.range (n i), if start n i + j = s then f i j else 0

private theorem fetch_eq (n : Fin t → ℕ) (f : Fin t → ℕ → ℕ) (u : (i : Fin t) × Fin (n i)) :
    fetch n f (finSigmaFinEquiv u) = f u.1 u.2 := by
  let g (v : (i : Fin t) × Fin (n i)) := if (finSigmaFinEquiv v).val = (finSigmaFinEquiv u).val
    then f v.1 v.2 else 0
  have eq : fetch n f (finSigmaFinEquiv u) = ∑ v, g v := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    rw [finSigmaFinEquiv_apply (n:=n) ⟨i,j⟩]
    rfl
  rw [eq]
  simp only [g,Fin.val_inj,Equiv.apply_eq_iff_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem finite_prod (I : Finset (Fin t)) (f : Fin t → BitString → ℕ)
    (run : ∀ i, UnaryFn (f i)) : UnaryFn (fun z => ∏ i ∈ I, f i z) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using UnaryFn.const 1
  | insert i I h ih => simpa only [Finset.prod_insert h] using (run i).mul ih

private theorem fetch_fp (n : BitString → Fin t → ℕ) (f : BitString → Fin t → ℕ → ℕ)
    (size : ∀ i, Polytime id unary (fun z => n z i))
    (read : ∀ i, Polytime oneIndex unary (fun p => f p.1 i p.2)) :
    Polytime oneIndex unary (fun p => fetch (n p.1) (f p.1) p.2) := by
  apply indexed_one
  intro x s hx hs
  have hn (i) := (unary_of_machine (size i)).comp hx
  unfold fetch
  apply finite_sum
  intro i
  have off : UnaryFn (fun z => start (n (x z)) i) :=
    finite_sum _ _ (fun j => hn (j.castLE i.isLt.le))
  have v := call1 (read i) (mem_FP_comp pairFst_mem_FP hx) UnaryFn.index
  refine ((hn i).sum (UnaryFn.ite (FPPred.eq (off.lift.add UnaryFn.index) hs.lift)
    v (UnaryFn.const 0))).of_eq ?_
  intro z
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

private def counts (S : Fin t → Samples a R m) (x : BitString) (i : Fin t) := (S i).count x
private def patterns (S : Fin t → Samples a R m) (i : Fin t) := (S i).patterns
private def den (S : Fin t → Samples a R m) (x : BitString) (i : Fin t) := (S i).denominator x
private def wt (S : Fin t → Samples a R m) (x : BitString) (i : Fin t) (j : ℕ) :=
  (S i).weight x j * ∏ u ∈ Finset.univ.erase i, den S x u
private def pat (S : Fin t → Samples a R m) (x : BitString) (i : Fin t) (j : ℕ) :=
  start (patterns S) i + (S i).pattern x j

private def combined (S : Fin t → Samples a R m) : Samples a R m where
  count x := ∑ i, counts S x i
  denominator x := t * ∏ i, den S x i
  weight x := fetch (counts S x) (wt S x)
  pattern x := fetch (counts S x) (pat S x)
  query x s side r := fetch (counts S x) (fun i j => (S i).query x j side r) s
  patterns := ∑ i, patterns S i
  mass p j :=
    let i := (finSigmaFinEquiv (n:=patterns S)).symm p
    t * (S i.1).mass i.2 j
  count_time := machine_of_unary (finite_sum _ _ (fun i => unary_of_machine (S i).count_time))
  den_time := machine_of_unary ((UnaryFn.const t).mul
    (finite_prod _ _ (fun i => unary_of_machine (S i).den_time)))
  weight_time := by
    apply fetch_fp (counts S) (wt S) (fun i => (S i).count_time)
    intro i
    apply indexed_one
    intro x s hx hs
    exact (call1 (S i).weight_time hx hs).mul
      (finite_prod _ _ (fun j => (unary_of_machine (S j).den_time).comp hx))
  pattern_time := by
    apply fetch_fp (counts S) (pat S) (fun i => (S i).count_time)
    intro i
    apply indexed_one
    intro x s hx hs
    exact (UnaryFn.const _).add (call1 (S i).pattern_time hx hs)
  query_time side r := fetch_fp (counts S) (fun x i j => (S i).query x j side r)
    (fun i => (S i).count_time) (fun i => (S i).query_time side r)

private theorem read_slot (S : Fin t → Samples a R m) (U : Fin t → Scheme b a) (x : BitString)
    (h : ∀ i, Reads (S i) x (U i)) (s : Fin (Fintype.card (Seeds U))) (f : Fin t → ℕ → ℕ) :
    fetch (counts S x) f s = f (splitSeed U s).1 (splitSeed U s).2 := by
  have eq : counts S x = fun i => (U i).seeds := funext fun i => (h i).count
  rw [eq,←fetch_eq (fun i => (U i).seeds) f (splitSeed U s)]
  simp only [splitSeed,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

private theorem mass (ht : 0<t) (U : Fin t → Scheme b a) (s : Fin (Fintype.card (Seeds U)))
    (j : Outcome a R m) :
    massAt R m (combine ht U) ((combine ht U).pattern s) j =
    t * massAt R m (U (splitSeed U s).1) ((U (splitSeed U s).1).pattern (splitSeed U s).2) j := by
  let i := (splitSeed U s).1
  let p := (U i).pattern (splitSeed U s).2
  let r := restrict (fits U i)
  let f (v : Fin (U i).dimension → ℝ) := Fintype.equivFin _ (fun side row =>
    Lax641446.ScoreKeys.gridIndex R m ((U i).entry p side v row) : Tables a (2*R*m+1))
  have mf : Measurable f := (measurable_of_finite _).comp (measurable_pi_lambda _
    fun side => measurable_pi_lambda _ fun row =>
      (Lax641446.ScoreKeys.grid_measurable R m).comp ((U i).measurable p side row))
  have mr : Measurable r := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have ms : MeasurableSet {v | f (r v) = j} := (mf.comp mr) (measurableSet_singleton j)
  have pre : (embed (d:=dimension U)) ⁻¹' {v | f (r v) = j} = {v | f v = j} := by
    ext v
    simp [r,restrict_embed]
  unfold massAt
  simp only [combine,Equiv.symm_apply_apply]
  change ((t:ℝ≥0∞) • ((U i).law p).map (embed (d:=dimension U))).real {v | f (r v) = j} =
    (t:ℝ) * ((U i).law p).real {v | f v = j}
  rw [Measure.real,Measure.smul_apply,Measure.map_apply embed_m ms,pre,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_natCast]
  rfl

/--
---
conclusion: Lax641446.SamplerSums.combine_readers
---
Use consecutive intervals for the seeds and the patterns. For the
weight numerator multiply by every other denominator. The component
count in the denominator cancels the scaling of the conditional masses.
Restriction after zero padding recovers the two original tables, so the
same outcome index can be used in each component.
-/
theorem combine_readers {a R m t : ℕ} (ht : 0<t) (S : Fin t → Samples a R m) :
    ∃ P : Samples a R m, ∀ {b : ℕ} (U : Fin t → Scheme b a) (x : BitString),
      (∀ i, Reads (S i) x (U i)) → Reads P x (combine ht U) := by
  refine ⟨combined S,?_⟩
  intro b U x h
  have pos (i) : 0<den S x i := (h i).positive
  refine ⟨?_,Nat.mul_pos ht (Finset.prod_pos fun i _ => pos i),?_,?_,?_⟩
  · simp only [combined,counts,combine,Seeds,Fintype.card_sigma,Fintype.card_fin,fun i => (h i).count]
  · intro s
    let u := splitSeed U s
    change (U u.1).weight u.2 / (t:ℚ) =
      (fetch (counts S x) (wt S x) s:ℚ)/(↑(t * ∏ i, den S x i):ℚ)
    rw [read_slot S U x h s,(h u.1).weights,←Finset.mul_prod_erase _ (den S x) (Finset.mem_univ u.1)]
    let y := ∏ j ∈ Finset.univ.erase u.1, den S x j
    have yp : 0<y := Finset.prod_pos fun j _ => pos j
    change ((S u.1).weight x u.2:ℚ)/↑(den S x u.1)/t =
      ↑((S u.1).weight x u.2*y)/(↑(t*(den S x u.1*y)):ℚ)
    push_cast
    have ny : (y:ℚ)≠0 := by positivity
    have nd : 0 < (den S x u.1:ℚ) := by exact_mod_cast pos u.1
    field_simp
  · intro s side r
    exact (read_slot S U x h s (fun i j => (S i).query x j side r)).trans
      ((h _).query _ side r)
  · intro s
    let u := splitSeed U s
    obtain ⟨p,hp,eq⟩ := (h u.1).entries u.2
    let v : (i : Fin t) × Fin (patterns S i) := ⟨u.1,p⟩
    refine ⟨finSigmaFinEquiv v,?_,?_⟩
    · change fetch _ (pat S x) _ = _
      rw [read_slot S U x h s,finSigmaFinEquiv_apply]
      exact congrArg (start (patterns S) u.1 + ·) hp
    · intro j
      rw [mass ht U s j]
      change (t:ℝ) * (let w := finSigmaFinEquiv.symm (finSigmaFinEquiv v)
                      (S w.1).mass w.2 j) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg ((t:ℝ) * ·) (eq j)

end
end Lax641446Proofs.SamplerSums
