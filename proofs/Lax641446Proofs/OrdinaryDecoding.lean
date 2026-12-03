import Lax641446.OrdinaryDecoding
import Mathlib.Tactic

namespace Lax641446Proofs.OrdinaryDecoding

open Lax641446.OrdinaryDecoding Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.FiniteWeights
noncomputable section
open scoped Classical

private theorem bit_nonneg (a : Bool) : 0 ≤ indicator a := by cases a <;> norm_num [indicator]

/--
---
conclusion: Lax641446.OrdinaryDecoding.sparse_tags
---
In the high-tag alternative, the independent rectangle test on sum signs and
the bounds on the two base-sign classes imply $1/32 ≤ 231λ+6564ζ$. The selected
mixing and calibration constants contradict this inequality.
-/
theorem sparse_tags {b : ℕ} (S : Primitive b) (ζ : ℝ) (tests : TagTests S ζ)
    (H : Response b) (cal : S.calibrated ζ H) : fraction (tag H) ≤ 416*ζ := by
  have nonnegative : 0 ≤ fraction (tag H) := div_nonneg
    (Finset.sum_nonneg (fun i _ => bit_nonneg _)) (Nat.cast_nonneg _)
  have four := Lax641446.FourCalibration.evidence S tests.four literal tests.laws tests.mixing ζ tests.pairMixing H cal
  have frac : Lax641446.FourCalibration.tagFraction (fun q a => H (literal q a)) = fraction (tag H) := by
    unfold Lax641446.FourCalibration.tagFraction fraction
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]; rfl
  dsimp only at four; rw [frac] at four
  obtain low | high := Lax641446.TagDichotomy.dichotomy tests.four (fun q a => H (literal q a)) _ _ _
    nonnegative (tests.mixing_small.trans (by norm_num)) tests.tolerance_pos
    (tests.tolerance_small.trans (by norm_num)) four
  · exact low
  have bounds := Lax641446.SumRectangles.bounds S tests.four literal sumLiteral tests.laws tests.triple
    tests.sumLaws tests.mixing ζ tests.mixing_small tests.tolerance_pos tests.tolerance_small
    tests.pairMixing tests.sumMixing tests.exchangeable H cal (by rw [frac]; exact high)
  change (∀ s, 1/4 ≤ Lax641446.SignedRectangles.classMass (baseSign H) s) ∧
    (∀ s, Lax641446.SignedRectangles.classError (baseSign H) (sumSign H) s ≤ classBound tests.mixing ζ) ∧
    Lax641446.SignedRectangles.rectError (sumSign H) ≤ rectangleBound tests.mixing ζ at bounds
  obtain ⟨balance,classes,rect⟩ := bounds
  have symm (i j : Fin b) : sumSign H i j = sumSign H j i := by
    unfold sumSign sumLiteral; congr 1; funext x; rw [Bool.xor_comm (x i) (x j)]
  have bound := Lax641446.SignedRectangles.incompatible tests.bits_pos (baseSign H) (sumSign H)
    symm _ _ rect balance classes
  unfold classBound rectangleBound nontags at bound
  linarith only [bound,tests.mixing_small,tests.tolerance_small]

private theorem local_choice {b : ℕ} {H : Response b} {i : Fin b} {a : Bool}
    (nt : tag H i = false) (lit : H (literal i a) = true) : a = decoded H i := by
  cases a <;> cases h₀ : H (literal i false) <;> cases h₁ : H (literal i true) <;>
    simp_all [tag,decoded]

private theorem single_le {k : ℕ} (f : Fin k → Bool) (i : Fin k) (h : f i = true) :
    1 ≤ ∑ j, indicator (f j) := by
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => indicator (f j))
    (fun j _ => bit_nonneg (f j)) (Finset.mem_univ i)
  simpa [h,indicator] using le

private theorem point {b : ℕ} (T : Test b) (H : Response b) (zero : H (fun _ => false) = false)
    (e : Fin T.seeds) (a : Fin T.arity → Bool) :
    indicator (H (T.event e a)) ≤
      (if a = T.answers (decoded H) e then indicator (T.passes e a) else 0) +
      (∑ i, indicator (tag H (T.query e i))) +
      ∑ i, indicator (H (T.event e a) && !(H (literal (T.query e i) (a i)))) := by
  let good : ℝ := if a = T.answers (decoded H) e then indicator (T.passes e a) else 0
  let tags (i : Fin T.arity) := tag H (T.query e i)
  let fails (i : Fin T.arity) := H (T.event e a) && !(H (literal (T.query e i) (a i)))
  change _ ≤ good + (∑ i, indicator (tags i)) + ∑ i, indicator (fails i)
  have ng : 0 ≤ good := by dsimp [good]; split <;> first | apply bit_nonneg | norm_num
  have nt : 0 ≤ ∑ i, indicator (tags i) := Finset.sum_nonneg (fun i _ => bit_nonneg _)
  have nf : 0 ≤ ∑ i, indicator (fails i) := Finset.sum_nonneg (fun i _ => bit_nonneg _)
  cases hit : H (T.event e a) with
  | false => exact add_nonneg (add_nonneg ng nt) nf
  | true =>
    change 1 ≤ _
    by_cases anyTag : ∃ i, tags i = true
    · obtain ⟨i,hi⟩ := anyTag; linarith only [single_le tags i hi,ng,nf]
    by_cases anyFail : ∃ i, fails i = true
    · obtain ⟨i,hi⟩ := anyFail; linarith only [single_le fails i hi,ng,nt]
    have same : a = T.answers (decoded H) e := by
      funext i
      have notTag : tags i = false := by cases h : tags i <;> simp_all
      have notFail : fails i = false := by cases h : fails i <;> simp_all
      have lit : H (literal (T.query e i) (a i)) = true := by simpa [fails,hit] using notFail
      exact local_choice notTag lit
    have pass : T.passes e a = true := by
      by_contra! fail
      have eq : T.event e a = fun _ => false := by funext y; simp [Test.event,fail]
      rw [eq,zero] at hit; contradiction
    have one : good = 1 := by simp only [good,if_pos same,pass]; rfl
    linarith

private theorem joint_mono {b : ℕ} (T : Test b) {f g : Fin T.seeds → (Fin T.arity → Bool) → ℝ}
    (h : ∀ e a, f e a ≤ g e a) : T.joint f ≤ T.joint g :=
  Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h e a) (by positivity)) (T.law.nonnegative e))

private theorem joint_add {b : ℕ} (T : Test b) (f g : Fin T.seeds → (Fin T.arity → Bool) → ℝ) :
    T.joint (fun e a => f e a + g e a) = T.joint f + T.joint g := by
  simp [Test.joint,Finset.sum_add_distrib,add_div,mul_add]

private theorem joint_sum {b : ℕ} (T : Test b) (f : Fin T.arity → Fin T.seeds → (Fin T.arity → Bool) → ℝ) :
    T.joint (fun e a => ∑ i, f i e a) = ∑ i, T.joint (f i) := by
  unfold Test.joint
  calc
    _ = ∑ e, ∑ i, T.law.weight e*((∑ a, f i e a)/(2:ℝ)^T.arity) := by
      apply Finset.sum_congr rfl; intro e _
      rw [Finset.sum_comm,Finset.sum_div,Finset.mul_sum]
    _ = _ := Finset.sum_comm

private theorem joint_query {b : ℕ} (T : Test b) (i : Fin T.arity) (f : Fin b → Bool) :
    T.joint (fun e _ => indicator (f (T.query e i))) = T.queryMass i f := by
  simp [Test.joint,Test.queryMass,Fintype.card_pi,Fintype.card_bool,nsmul_eq_mul]

private theorem joint_good {b : ℕ} (T : Test b) (y : Assignment b) :
    T.joint (fun e a => if a = T.answers y e then indicator (T.passes e a) else 0) =
      T.accept y/(2:ℝ)^T.arity := by
  simp only [Test.joint,Test.accept,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.sum_div, mul_div_assoc']

/--
---
conclusion: Lax641446.OrdinaryDecoding.obstruction
---
Decode each bit once from the positive literal. Outside the tag and comparison
errors, a positive match event forces every target bit to be the decoded answer and
the seeded test to pass. Average over the independent uniform target. Summing the
errors contradicts the ordinary test that rejects the decoded assignment.
-/
theorem obstruction {b : ℕ} (S : Primitive b) (ζ : ℝ) (checks : Checks S ζ) :
    ¬ ∃ H, S.calibrated ζ H := by
  rintro ⟨H,cal⟩
  have zerob := cal.1 checks.zeroType
  rw [checks.zeroLaw,checks.zeroTarget,sub_zero] at zerob
  have zero : H (fun _ => false) = false := by
    cases e : H (fun _ => false)
    · rfl
    · rw [e] at zerob; norm_num [indicator] at zerob; linarith [checks.tagTests.tolerance_small]
  obtain ⟨j,reject⟩ := checks.rejects (decoded H)
  let T := checks.test j
  have raw := joint_mono T (point T H zero)
  rw [joint_add,joint_add,joint_good,joint_sum,joint_sum] at raw
  simp only [joint_query] at raw
  have tags := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (checks.marginal j i (tag H)).trans (mul_le_mul_of_nonneg_left (Lax641446.OrdinaryDecoding.sparse_tags S ζ checks.tagTests H cal) checks.nonnegative))
  have orders := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (checks.comparisonLaw j i H).le.trans (cal.2 (checks.comparison j i)).le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tags orders
  have matchCal := (abs_lt.mp (cal.1 (checks.matchType j))).1
  rw [checks.matchTarget,checks.matchLaw] at matchCal
  change ∑ i, T.queryMass i (tag H) ≤ _ at tags
  change ∑ i, T.orderError H i ≤ _ at orders
  change T.joint (fun e a => indicator (H (T.event e a))) ≤
    T.accept (decoded H)/(2:ℝ)^T.arity + (∑ i, T.queryMass i (tag H)) + ∑ i, T.orderError H i at raw
  change -ζ < T.joint (fun e a => indicator (H (T.event e a)))-1/(2:ℝ)^T.arity at matchCal
  have pos : 0 < (2:ℝ)^T.arity := by positivity
  have bound : (1-T.accept (decoded H))/(2:ℝ)^T.arity ≤ (1+T.arity+416*T.arity*checks.B)*ζ := by
    rw [sub_div]
    dsimp only [T] at *
    linarith only [raw,tags,orders,matchCal]
  have h := (div_le_iff₀ pos).mp bound
  have slack := checks.slack j
  change (2:ℝ)^T.arity*(1+T.arity+416*T.arity*checks.B)*ζ < checks.eta at slack
  change checks.eta ≤ 1-T.accept (decoded H) at reject
  linarith only [h,slack,reject]

end
end Lax641446Proofs.OrdinaryDecoding
