import Lax641446.PrimitiveFamily
import Lax641446Proofs.SumRectangles
import Mathlib.Tactic.DeriveFintype

namespace Lax641446Proofs.PrimitiveFamily

open Lax641446.ExteriorSelection Lax641446.OrdinaryDecoding Lax641446.RoundedScores
open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446.TripleCalibration
open Lax641446.ConditionalComparisons Lax641446.SumRectangles Lax641446.FiniteWeights
open Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.PrimitiveFamily
open Lax641446Proofs.PrefixLaws Lax641446Proofs.ConditionalComparisons
open Lax641446Proofs.FourCalibration Lax641446Proofs.TripleCalibration
open scoped Classical BigOperators
noncomputable section

abbrev nodes {b : ℕ} (D : BitSystem b) := Node D.count (fun j => (D.test j).arity)
abbrev arrows {b : ℕ} (D : BitSystem b) := Arrow D.count (fun j => (D.test j).arity)

def name {b : ℕ} (D : BitSystem b) (n : Name D.count) : Fin (system D).types :=
  address (.inl n : nodes D)

def relation {b : ℕ} (D : BitSystem b) (e : Order D.count (fun j => (D.test j).arity)) :
    Fin (system D).orders := arrow (.inl e : arrows D)

theorem name_law {b : ℕ} (D : BitSystem b) (n : Name D.count) :
    (system D).law (name D n)=(typeOf D n).law := by simp [system,package,name,chooseType]

theorem name_target {b : ℕ} (D : BitSystem b) (n : Name D.count) :
    (system D).target (name D n)=(typeOf D n).target := by simp [system,package,name,chooseType]

theorem edge_pair {b : ℕ} (D : BitSystem b) (e : Order D.count (fun j => (D.test j).arity)) :
    (system D).pair (relation D e)=(Lax641446.PrimitiveFamily.orderOf D e).pair := by simp [system,package,relation,rawPair]

def anchor {b : ℕ} (D : BitSystem b) : Anchor (system D) where
  top := name D .one
  law := name_law D .one
  target := name_target D .one
  toTop s := by
    refine ⟨arrow (.inr (address.symm s) : arrows D),?_,?_⟩ <;>
      simp [system,package,side,name]
    exact Equiv.apply_symm_apply address s

def baseLaws {b : ℕ} (D : BitSystem b) : Lax641446.FourCalibration.Laws (system D) D.four literal where
  nonempty := D.bits_pos
  literalType := name D (.literal false)
  literalTarget := name_target D _
  literalLaw := name_law D _
  eventType sg := name D (.tuple false sg)
  eventTarget _ := name_target D _
  eventLaw _ := name_law D _
  via sg i := relation D (.tuple false sg i)
  pairLaw _ _ := edge_pair D _

def crossedLaws {b : ℕ} (D : BitSystem b) : Lax641446.FourCalibration.Laws (system D) (cross D.four) (sums sumLiteral) where
  nonempty := Nat.mul_pos D.bits_pos D.bits_pos
  literalType := name D (.literal true)
  literalTarget := name_target D _
  literalLaw := name_law D _
  eventType sg := name D (.tuple true sg)
  eventTarget _ := name_target D _
  eventLaw _ := name_law D _
  via sg i := relation D (.tuple true sg i)
  pairLaw _ _ := edge_pair D _

def tripleLaws {b : ℕ} (D : BitSystem b) : Lax641446.TripleCalibration.Laws (system D) literal sumLiteral where
  nonempty := D.bits_pos
  eventType sg := name D (.triple sg)
  eventTarget _ := name_target D _
  eventLaw _ := name_law D _
  via sg i := relation D (.triple sg i)
  pairLaw _ _ := edge_pair D _

theorem ordinary_avg {b : ℕ} (T : Test b) (f : Fin T.seeds → (Fin T.arity → Bool) → ℝ) :
    mean (ordinaryDraw T) (fun p => f p.1 p.2)=T.joint f := by
  rw [ordinaryDraw,mean_joint]
  simp only [mean_uniform,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem honest_range {b : ℕ} (D : BitSystem b) : 0 < (system D).honest ∧ (system D).honest < 1 := by
  let S := system D
  have positive (f : Fin S.types → ℝ) (nf : ∀ s, 0 ≤ f s) (i : Fin S.types) (hi : 0 < f i) : 0 < mean S.mix f :=
    (mul_pos (S.positive i) hi).trans_le (Finset.single_le_sum (s:=Finset.univ) (f:=fun s => S.mix.weight s*f s)
      (fun s _ => mul_nonneg (S.mix.nonnegative s) (nf s)) (Finset.mem_univ i))
  have top : S.target (name D .one)=1 := name_target D _
  have zero : S.target (name D .zero)=0 := name_target D _
  have pos := positive S.target (fun s => (S.range s).1) (name D .one) (by rw [top]; norm_num)
  have lt := positive (fun s => 1-S.target s) (fun s => sub_nonneg.mpr (S.range s).2)
    (name D .zero) (by rw [zero]; norm_num)
  rw [mean_sub,mean_const] at lt
  exact ⟨pos,sub_pos.mp lt⟩

theorem questionMix {b : ℕ} (D : BitSystem b) : Mixing D.four D.mixing :=
  Lax641446.MaskedWalk.pairs D.questions D.mixing (Lax641446.RankWalk.spatial D.questions D.mixing D.walk)

theorem uniform_field {b : ℕ} (D : BitSystem b) (j : Fin D.count) :
    Lax641446.FieldQuestions.Uniform D.questions (D.fieldTest j) :=
  Fin.cases (Lax641446.FieldQuestions.line_uniform D.questions) D.uniform j

/--
---
conclusion: Lax641446.PrimitiveFamily.bit_gap
---
Decode every mask vector to one field value. If every binary law passes
often, the public line law permits simultaneous correction. Each additional
law has uniform field positions, so the change in its rejection probability
is at most its number of positions times the changed fraction. This
contradicts the gap for the corrected field oracle.
-/
theorem bit_gap {b : ℕ} (D : BitSystem b) (η : ℝ) (gap : FieldGap D η) (y : Assignment b) :
    ∃ j, η ≤ 1-(D.test j).accept y := by
  obtain ⟨δ,pos,rate,small,margin,budget,impossible⟩ := gap.correctable
  let P := D.questions
  let f := Lax641446.FieldQuestions.decodedOracle P D.walk.bit y
  by_contra! all
  have decoded (j : Fin D.count) : Lax641446.FieldQuestions.rejection P (D.fieldTest j) f ≤ η :=
    (Lax641446.FieldQuestions.decode_rejection P D.walk.bit _ y).trans (all j).le
  have line := decoded 0
  change Lax641446.FieldQuestions.rejection P (Lax641446.FieldQuestions.lineTest P) f ≤ η at line
  rw [Lax641446.FieldQuestions.line_rejection] at line
  obtain ⟨H,g,stable,few,changed,lines⟩ := Lax641446.QuadraticCorrection.correct P D.mixing D.walk f δ pos
    small margin budget (line.trans rate)
  obtain ⟨j,tooMuch⟩ := impossible H g stable few lines
  have perturb := Lax641446.FieldQuestions.perturb P (D.ordinary j) (D.uniform j) f g
  have before := decoded j.succ
  change Lax641446.FieldQuestions.rejection P (D.ordinary j) f ≤ η at before
  have extra := mul_le_mul_of_nonneg_left changed (by positivity : (0:ℝ) ≤ (D.ordinary j).arity)
  linarith only [perturb,before,extra,tooMuch]

def checks {b : ℕ} (D : BitSystem b) (ζ η : ℝ) (nz : 0 ≤ ζ) (small : ζ ≤ 1/10^8)
    (slack : ∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*ζ < η)
    (no : ∀ y, ∃ j, η ≤ 1-(D.test j).accept y) : Checks (system D) ζ where
  count := D.count
  test := D.test
  B := D.B
  nonnegative := by positivity
  eta := η
  zeroType := name D .zero
  zeroTarget := name_target D _
  zeroLaw H := by
    rw [name_law]; exact mean_certain (fun _ => false) (fun r => indicator (H r))
  matchType j := name D (.ordinary j)
  matchTarget _ := name_target D _
  matchLaw j H := by
    rw [name_law]; change mean (mapLaw (ordinaryDraw (D.test j)) _) (fun r => indicator (H r)) = _
    rw [mean_map]; exact ordinary_avg (D.test j) (fun e a => indicator (H ((D.test j).event e a)))
  comparison j i := relation D (.ordinary ⟨j,i⟩)
  comparisonLaw j i H := by
    rw [edge_pair]; symm; change mean (mapLaw (ordinaryDraw (D.test j)) _) _ = _
    rw [mean_map]; exact ordinary_avg (D.test j) (fun e a => indicator (H ((D.test j).event e a) && !(H (literal ((D.test j).query e i) (a i)))))
  marginal := fun j => Lax641446.FieldQuestions.marginal _ _ _ (uniform_field D j)
  tagTests := {
    bits_pos := D.bits_pos, mixing := D.mixing, mixing_small := D.small
    tolerance_pos := nz, tolerance_small := small, four := D.four, laws := baseLaws D
    pairMixing := questionMix D, triple := tripleLaws D, sumLaws := crossedLaws D
    sumMixing := Lax641446.ProductMixing.independent D.four D.mixing (questionMix D) D.questions.exchangeable
    exchangeable := D.questions.exchangeable (Equiv.swap 0 1)
  }
  slack := slack
  rejects := no

theorem honest_literal (v : Bool) : (𝔼 a, indicator (decide (v=a)))=1/2 := by
  rw [bool_expect]; cases v <;> norm_num [indicator]

theorem bitlaw_truth {b q : ℕ} (hq : 0 < q) (L : Fin q → Bool → Predicate b) (w : Assignment b)
    (v : Fin q → Bool) (eval : ∀ i a, L i a w = decide (v i=a)) :
    mean (bitLaw hq L) (fun r => indicator (r w))=1/2 := by
  rw [bitLaw,mean_map,mean_joint]; simp only [mean_uniform,eval,honest_literal,mean_const]

theorem complement {α : Type} [Fintype α] (P : Law α) (f : α → Bool) :
    mean P (fun a => indicator (!(f a))) = 1-mean P (fun a => indicator (f a)) := by
  have pt (a) : indicator (!(f a))=1-indicator (f a) := by cases f a <;> norm_num [indicator]
  simp only [pt,mean_sub,mean_const]

theorem even_target (v : Fin 4 → Bool) (h : odd v=false) (t : EvenTargets) :
    (∀ i, v i=target t i) ↔ (v 0,v 1,v 2)=t := by
  obtain ⟨r,s,t⟩ := t; constructor
  · intro h; exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  · intro h0; injection h0 with eq1 eq2; injection eq2 with eq3 eq4; subst r; subst s; subst t
    intro i; fin_cases i
    · rfl
    · rfl
    · rfl
    · change v 3 = (v 0 ^^ (v 1 ^^ v 2))
      cases a : v 0 <;> cases b : v 1 <;> cases c : v 2 <;> cases d : v 3 <;> simp_all [odd]

theorem tuple_truth {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (w : Assignment b) (v : Fin q → Bool)
    (ev : ∀ i a, L i a w=decide (v i=a))
    (parity : ∀ e, 0 < D.law.weight e → odd (fun i => v (D.query e i))=false) (sg : Bool) :
    mean (draw D) (fun x => indicator (event D L sg x w)) = if sg then 1/8 else 7/8 := by
  have yes : mean (draw D) (fun x => indicator (matchEvent D L x.1 x.2 w))=1/8 := by
    rw [draw,mean_joint]; simp only [mean_uniform]
    rw [← mean_const D.law (1/8)]
    apply mean_congr; intro e he
    let z := fun i => v (D.query e i)
    have eq (t : EvenTargets) : matchEvent D L e t w = decide ((z 0,z 1,z 2)=t) := by
      simp only [matchEvent,conjunction,ev,decide_eq_true_eq]
      change decide (∀ i, z i=target t i) = decide ((z 0,z 1,z 2)=t)
      exact decide_eq_decide.mpr (even_target z (parity e he) t)
    simp only [eq,Fintype.expect_eq_sum_div_card]
    simp [indicator,EvenTargets,Fintype.card_prod]
  cases sg with
  | true => exact yes
  | false =>
    change mean (draw D) (fun x => indicator (!(matchEvent D L x.1 x.2 w)))=7/8
    rw [complement,yes]; norm_num

theorem honest_occurrence (i : Fin 4) (sg v : Bool) :
    (𝔼 t : EvenTargets, indicator (decide (v=(if sg then target t i else !(target t i)))))=1/2 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [EvenTargets,Fintype.sum_prod_type,Fintype.sum_bool]
  cases sg <;> cases v <;> fin_cases i <;> norm_num [indicator,target,answers,EvenTargets]

theorem tuple_marginal {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (w : Assignment b)
    (v : Fin q → Bool) (ev : ∀ i a, L i a w=decide (v i=a)) (sg : Bool) (i : Fin 4) :
    mean (draw D) (fun x => indicator (selected D L sg i x w)) = 1/2 := by
  rw [draw,mean_joint]; simp only [mean_uniform,selected,ev,honest_occurrence,mean_const]

theorem tuple_side {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (w : Assignment b)
    (v : Fin q → Bool) (ev : ∀ i a, L i a w=decide (v i=a))
    (parity : ∀ e, 0 < D.law.weight e → odd (fun i => v (D.query e i))=false)
    (sg right : Bool) (i : Fin 4) :
    mean (draw D) (fun x => indicator (((if right then (endpoints D L sg i x).2 else (endpoints D L sg i x).1)) w)) =
      if right=sg then 1/2 else if sg then 1/8 else 7/8 := by
  cases sg <;> cases right <;> simp only [ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false]
  · exact tuple_marginal D L w v ev false i
  · exact tuple_truth D L w v ev parity false
  · exact tuple_truth D L w v ev parity true
  · exact tuple_marginal D L w v ev true i

def sumValue {b : ℕ} (w : Assignment b) (p : Fin (b*b)) := w (finProdFinEquiv.symm p).1 ^^ w (finProdFinEquiv.symm p).2

theorem cross_parity {b : ℕ} (D : BitSystem b) (w : Assignment b) (h : Perfect D w)
    (e : Fin (cross D.four).seeds) (pos : 0 < (cross D.four).law.weight e) :
    odd (fun i => sumValue w ((cross D.four).query e i))=false := by
  let a := (finProdFinEquiv.symm e).1
  let b' := (finProdFinEquiv.symm e).2
  have he := map_equiv_weight (joint D.four.law D.four.law) (finProdFinEquiv (m:=D.four.seeds) (n:=D.four.seeds)) e
  have both : 0 < D.four.law.weight a * D.four.law.weight b' := pos.trans_eq he
  have ha := h.1 a (pos_of_mul_pos_left both (D.four.law.nonnegative _))
  have hb := h.1 b' (pos_of_mul_pos_right both (D.four.law.nonnegative _))
  have hom (f g : Fin 4 → Bool) : odd (fun i => f i ^^ g i)=(odd f ^^ odd g) := by
    simp only [odd,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  simp only [cross,sumValue,Equiv.symm_apply_apply]
  change odd (fun i => w (D.four.query a i) ^^ w (D.four.query b' i))=false
  rw [hom (fun i => w (D.four.query a i)) (fun i => w (D.four.query b' i)),ha,hb]; rfl

theorem triple_truth {b : ℕ} (D : BitSystem b) (w : Assignment b) (sg : Bool) :
    mean (draws b D.bits_pos) (fun x => indicator (hit literal sumLiteral sg x w)) = if sg then 1/4 else 3/4 := by
  have yes : mean (draws b D.bits_pos) (fun x => indicator (hit literal sumLiteral true x w))=1/4 := by
    have eq (i j : Fin b) (a b' : Bool) : hit literal sumLiteral true ((i,j),(a,b')) w =
        decide (w i=a ∧ w j=b') := by
      unfold hit; simp only [ite_true,conjunction,Fin.forall_fin_succ]
      cases h : w i <;> cases g : w j <;> cases a <;> cases b' <;> simp [choose,lit,bits,literal,sumLiteral,h,g]
    have avg (i j : Fin b) : (𝔼 a, 𝔼 b', indicator (decide (w i=a ∧ w j=b')))=1/4 := by
      simp_rw [bool_expect]; cases w i <;> cases w j <;> norm_num [indicator]
    let _ : Nonempty (Fin b) := ⟨⟨0,D.bits_pos⟩⟩
    rw [draw_mean]; simp only [eq,avg,Fintype.expect_const]
  cases sg with
  | true => exact yes
  | false =>
    change mean (draws b D.bits_pos) (fun x => indicator (!(hit literal sumLiteral true x w))) = 3/4
    rw [complement,yes]; norm_num

theorem triple_marginal {b : ℕ} (D : BitSystem b) (w : Assignment b) (sg : Bool) (i : Fin 3) :
    mean (draws b D.bits_pos) (fun x => indicator (choose literal sumLiteral sg i x w))=1/2 := by
  have cond (j k : Fin b) : (𝔼 a, 𝔼 d, indicator (choose literal sumLiteral sg i ((j,k),(a,d)) w))=1/2 := by
    simp_rw [bool_expect]; fin_cases i <;> cases sg <;> cases u : w j <;> cases v : w k <;>
      norm_num [choose,lit,literal,sumLiteral,bits,u,v,indicator]
  let _ : Nonempty (Fin b) := ⟨⟨0,D.bits_pos⟩⟩
  rw [draw_mean]; simp only [cond,Fintype.expect_const]

theorem test_truth {b : ℕ} (T : Test b) (w : Assignment b)
    (yes : ∀ e, 0 < T.law.weight e → T.passes e (T.answers w e)=true) :
    mean (ordinaryDraw T) (fun x => indicator (T.event x.1 x.2 w))=1/(2:ℝ)^T.arity := by
  rw [ordinaryDraw,mean_joint]
  rw [← mean_const T.law (1/(2:ℝ)^T.arity)]
  apply mean_congr; intro e he
  have ev (a : Fin T.arity → Bool) : T.event e a w=decide (a=T.answers w e) := by
    by_cases eq : a=T.answers w e
    · simp [eq,Test.event,yes e he]
    · simp [Test.event,eq]
  rw [mean_uniform,Fintype.expect_eq_sum_div_card]
  simp [ev,indicator]

theorem fair_position {n : ℕ} (i : Fin n) (v : Bool) :
    (𝔼 a : Fin n → Bool, indicator (decide (v=a i)))=1/2 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun a i => !(a i),fun a i => !(a i),fun a => by simp,fun a => by simp⟩
  let f (a : Fin n → Bool) := indicator (decide (v=a i))
  have add (x y : Bool) : indicator (decide (x=y))+indicator (decide (x=(!y)))=1 := by cases x <;> cases y <;> norm_num [indicator]
  have pt (a) : f a+f (flip a)=1 := add v (a i)
  have eq := Fintype.expect_equiv flip (fun a => f (flip a)) f (fun _ => rfl)
  have one : (𝔼 a, (f a+f (flip a)))=1 := by simp [pt]
  rw [Finset.expect_add_distrib,eq] at one
  change (𝔼 a, f a)=1/2; linarith

theorem ordinary_marginal {b : ℕ} (T : Test b) (w : Assignment b) (i : Fin T.arity) :
    mean (ordinaryDraw T) (fun x => indicator (literal (T.query x.1 i) (x.2 i) w)) = 1/2 := by
  rw [ordinaryDraw,mean_joint]
  simp only [literal,mean_uniform,fair_position,mean_const]

theorem type_truth {b : ℕ} (D : BitSystem b) (w : Assignment b) (h : Perfect D w) (n : Name D.count) :
    mean (typeOf D n).law (fun r => indicator (r w)) = (typeOf D n).target := by
  cases n with
  | zero => simp [typeOf,mean_certain,indicator]
  | one => simp [typeOf,mean_certain,unitPred,indicator]
  | literal paired =>
    cases paired
    · exact bitlaw_truth D.bits_pos literal w w (fun _ _ => rfl)
    · exact bitlaw_truth (Nat.mul_pos D.bits_pos D.bits_pos) (sums sumLiteral) w (sumValue w) (fun _ _ => rfl)
  | tuple paired sg =>
    cases paired <;> simp only [typeOf,tuples,mean_map]
    · exact tuple_truth D.four literal w w (fun _ _ => rfl) h.1 sg
    · exact tuple_truth (cross D.four) (sums sumLiteral) w (sumValue w) (fun _ _ => rfl) (cross_parity D w h) sg
  | triple sg =>
    simp only [typeOf,mean_map]
    exact triple_truth D w sg
  | ordinary j =>
    simp only [typeOf,mean_map]
    exact test_truth (D.test j) w (h.2 j)

theorem side_mean {b : ℕ} {α : Type} [Fintype α] (P : Law α) (g : α → Predicate b × Predicate b)
    (right : Bool) (w : Assignment b) :
    mean (mapLaw (mapLaw P g) (if right then Prod.snd else Prod.fst)) (fun r => indicator (r w)) =
      mean P (fun a => indicator ((if right then (g a).2 else (g a).1) w)) := by
  cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true,mean_map]

theorem order_truth {b : ℕ} (D : BitSystem b) (w : Assignment b) (h : Perfect D w)
    (e : Order D.count (fun j => (D.test j).arity)) (right : Bool) :
    mean (mapLaw (Lax641446.PrimitiveFamily.orderOf D e).pair (if right then Prod.snd else Prod.fst)) (fun r => indicator (r w)) =
      (Lax641446.PrimitiveFamily.orderOf D e).value right := by
  cases e with
  | tuple paired sg i =>
    cases paired <;> simp only [Lax641446.PrimitiveFamily.orderOf,fourOrder,fromSamples,side_mean]
    · exact tuple_side D.four literal w w (fun _ _ => rfl) h.1 sg right i
    · exact tuple_side (cross D.four) (sums sumLiteral) w (sumValue w) (fun _ _ => rfl) (cross_parity D w h) sg right i
  | triple sg i =>
    simp only [Lax641446.PrimitiveFamily.orderOf,fromSamples,side_mean]
    cases sg <;> cases right <;> simp only [ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false]
    · exact triple_marginal D w false i
    · exact triple_truth D w false
    · exact triple_truth D w true
    · exact triple_marginal D w true i
  | ordinary query =>
    obtain ⟨j,i⟩ := query
    simp only [Lax641446.PrimitiveFamily.orderOf,fromSamples,side_mean]
    cases right
    · exact test_truth (D.test j) w (h.2 j)
    · exact ordinary_marginal (D.test j) w i

/--
---
conclusion: Lax641446.PrimitiveFamily.build
---
Sample the actual primitive predicates and all of their joint comparisons. A perfect
assignment evaluates every type at its prescribed frequency. In a negative instance
the same family supplies the comparison and calibration laws of the ordinary decoder.
-/
theorem build {b : ℕ} (D : BitSystem b) : Nonempty (Realization D) := by
  refine ⟨⟨anchor D,(honest_range D).1,(honest_range D).2,?_,?_,?_⟩⟩
  · intro i; simp [system,package,Lax641446.FourCalibration.uniform]
  · intro w h i
    change mean (chooseType (typeOf D) (Lax641446.PrimitiveFamily.orderOf D) (address.symm i)).law (fun r => indicator (r w)) =
      (chooseType (typeOf D) (Lax641446.PrimitiveFamily.orderOf D) (address.symm i)).target
    cases address.symm i with
    | inl n => exact type_truth D w h n
    | inr p => exact order_truth D w h p.1 p.2
  · intro ζ η hz small slack no
    exact ⟨checks D ζ η hz small slack no⟩

end
end Lax641446Proofs.PrimitiveFamily
