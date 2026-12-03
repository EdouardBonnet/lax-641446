import Lax641446.OrdinaryDecoding
import Lax641446.ConditionalComparisons
import Lax641446.MaskedParity
import Mathlib.Tactic.DeriveFintype

/-!
---
title: Building the primitive family from the ordinary and parity bit tests
type: construction
---
A primitive predicate is an actual function on assignments. The construction
uses independently sampled targets for each ordinary test, even targets for
parity tests, and both constant predicates. All order comparisons use one
joint sample for their two endpoints.
-/

namespace Lax641446.PrimitiveFamily

open Lax641446.ExteriorSelection Lax641446.OrdinaryDecoding Lax641446.RoundedScores
open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446.ConditionalComparisons
open Lax641446.SumRectangles Lax641446.FiniteWeights
open Lax641446.TripleCalibration Lax641446.EntropyRounding Lax641446.PrefixLaws
open scoped Classical BigOperators
noncomputable section

structure BitSystem (b : ℕ) where
  bits_pos : 0 < b
  questions : MaskedParity.Presentation b
  mixing : ℝ
  small : mixing ≤ 1/10^6
  mixing_nonnegative : 0 ≤ mixing
  pairs : ∀ i j, i ≠ j → ∀ f : Fin b → ℝ,
    |mean questions.four.law (fun e => f (questions.four.query e i)*f (questions.four.query e j))-(𝔼 a, f a)^2|
      ≤ mixing*((𝔼 a, (f a)^2)-(𝔼 a, f a)^2)
  count : ℕ
  test : Fin count → Test b
  B : ℝ
  B_nonnegative : 0 ≤ B
  query_bound : ∀ j i f, (test j).queryMass i f ≤ B*fraction f

abbrev BitSystem.four {b : ℕ} (D : BitSystem b) := D.questions.four

def Perfect {b : ℕ} (D : BitSystem b) (w : Assignment b) : Prop :=
  (∀ e, 0 < D.four.law.weight e → odd (fun i => w (D.four.query e i)) = false) ∧
  ∀ j e, 0 < (D.test j).law.weight e → (D.test j).passes e ((D.test j).answers w e) = true

structure SampleType (b : ℕ) where
  law : Law (Predicate b)
  target : ℝ
  range : 0 ≤ target ∧ target ≤ 1

structure PairType (b : ℕ) where
  pair : Law (Predicate b × Predicate b)
  value : Bool → ℝ
  range : ∀ side, 0 ≤ value side ∧ value side ≤ 1
  ordered : ∀ p, 0 < pair.weight p → ∀ y, p.1 y=true → p.2 y=true

inductive Name (k : ℕ) where
  | zero
  | one
  | literal (paired : Bool)
  | tuple (paired : Bool) (positive : Bool)
  | triple (positive : Bool)
  | ordinary (j : Fin k)
  deriving DecidableEq, Fintype

inductive Order (k : ℕ) (ar : Fin k → ℕ) where
  | tuple (paired : Bool) (positive : Bool) (i : Fin 4)
  | triple (positive : Bool) (i : Fin 3)
  | ordinary (query : (j : Fin k) × Fin (ar j))
  deriving DecidableEq, Fintype

abbrev Node (k : ℕ) (ar : Fin k → ℕ) := Name k ⊕ (Order k ar × Bool)
abbrev Arrow (k : ℕ) (ar : Fin k → ℕ) := Order k ar ⊕ Node k ar

def address {k : ℕ} {ar : Fin k → ℕ} := Fintype.equivFin (Node k ar)
def arrow {k : ℕ} {ar : Fin k → ℕ} := Fintype.equivFin (Arrow k ar)

def anchorPair {b : ℕ} (P : Law (Predicate b)) : Law (Predicate b × Predicate b) where
  weight v := if v.2=unitPred then P.weight v.1 else 0
  nonnegative v := by split <;> first | exact P.nonnegative _ | exact le_rfl
  total := by rw [Fintype.sum_prod_type]; simpa using P.total

theorem fst_weight {α β : Type} [Fintype α] [Fintype β] (P : Law (α × β)) (a : α) :
    (mapLaw P Prod.fst).weight a = ∑ b, P.weight (a,b) := by
  simp only [mapLaw,Fintype.sum_prod_type]; rw [Finset.sum_comm]; simp

theorem snd_weight {α β : Type} [Fintype α] [Fintype β] (P : Law (α × β)) (b : β) :
    (mapLaw P Prod.snd).weight b = ∑ a, P.weight (a,b) := by
  simp [mapLaw,Fintype.sum_prod_type]

def chooseType {b k : ℕ} {ar : Fin k → ℕ} (P : Name k → SampleType b) (E : Order k ar → PairType b) :
    Node k ar → SampleType b
  | .inl n => P n
  | .inr (i,sg) => ⟨mapLaw (E i).pair (if sg then Prod.snd else Prod.fst),(E i).value sg,(E i).range sg⟩

def rawPair {b k : ℕ} {ar : Fin k → ℕ} (P : Name k → SampleType b) (E : Order k ar → PairType b) :
    Arrow k ar → Law (Predicate b × Predicate b)
  | .inl i => (E i).pair
  | .inr s => anchorPair (chooseType P E s).law

def side {k : ℕ} {ar : Fin k → ℕ} (sg : Bool) : Arrow k ar → Node k ar
  | .inl i => .inr (i,sg)
  | .inr s => if sg then .inl .one else s

def package {b k : ℕ} {ar : Fin k → ℕ} (P : Name k → SampleType b) (E : Order k ar → PairType b)
    (unit : (P .one).law=certain unitPred) : Primitive b where
  types := Fintype.card (Node k ar)
  mix := uniform _ ⟨address (.inl .one : Node k ar)⟩
  positive i := by
    have z : 0 < Fintype.card (Node k ar) := Fintype.card_pos_iff.mpr ⟨.inl .one⟩
    simp only [Lax641446.FourCalibration.uniform,Fintype.card_fin]; positivity
  law i := (chooseType P E (address.symm i)).law
  target i := (chooseType P E (address.symm i)).target
  range i := (chooseType P E (address.symm i)).range
  orders := Fintype.card (Arrow k ar)
  left e := address (side false (arrow.symm e))
  right e := address (side true (arrow.symm e))
  pair e := rawPair P E (arrow.symm e)
  fst_law e r := by
    simp only [Equiv.symm_apply_apply]; cases arrow.symm e with
    | inl i => exact (fst_weight (E i).pair r).symm
    | inr s => simp [side,rawPair,anchorPair]
  snd_law e r := by
    simp only [Equiv.symm_apply_apply]; cases arrow.symm e with
    | inl i => exact (snd_weight (E i).pair r).symm
    | inr s =>
      simp only [side,ite_true,chooseType,unit,rawPair,anchorPair,certain]
      by_cases eq : r=unitPred
      · simp [eq,Law.total]
      · simp [eq,Ne.symm eq]
  inclusion e r r' he y hy := by
    cases eq : arrow.symm e with
    | inl i =>
      rw [eq] at he; exact (E i).ordered (r,r') he y hy
    | inr s =>
      rw [eq] at he
      have hr : r'=unitPred := by by_contra ne; simp [rawPair,anchorPair,ne] at he
      rw [hr]; rfl

theorem support_map {α β : Type} [Fintype α] [Fintype β] (P : Law α) (f : α → β) (y : β)
    (pos : 0 < (mapLaw P f).weight y) : ∃ x, f x=y := by
  by_contra! ne; simp [mapLaw,ne] at pos

def fromSamples {b : ℕ} {α : Type} [Fintype α] (P : Law α) (f : α → Predicate b × Predicate b)
    (target : Bool → ℝ) (range : ∀ s, 0 ≤ target s ∧ target s ≤ 1)
    (incl : ∀ x y, (f x).1 y=true → (f x).2 y=true) : PairType b :=
  ⟨mapLaw P f,target,range,fun e he => by obtain ⟨x,rfl⟩ := support_map P f e he; exact incl x⟩

def ordinaryDraw {b : ℕ} (T : Test b) := joint T.law (uniform (Fin T.arity → Bool) inferInstance)

def bitLaw {b q : ℕ} (hq : 0 < q) (L : Fin q → Bool → Predicate b) :=
  mapLaw (joint (indices q hq) (uniform Bool inferInstance)) (fun p => L p.1 p.2)

def tuples {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b) (sg : Bool) : SampleType b :=
  ⟨mapLaw (draw D) (event D L sg),if sg then 1/8 else 7/8,by cases sg <;> norm_num⟩

def typeOf {b : ℕ} (D : BitSystem b) : Name D.count → SampleType b
  | .zero => ⟨certain (fun _ => false),0,by norm_num⟩
  | .one => ⟨certain unitPred,1,by norm_num⟩
  | .literal false => ⟨bitLaw D.bits_pos literal,1/2,by norm_num⟩
  | .literal true => ⟨bitLaw (Nat.mul_pos D.bits_pos D.bits_pos) (sums sumLiteral),1/2,by norm_num⟩
  | .tuple false sg => tuples D.four literal sg
  | .tuple true sg => tuples (cross D.four) (sums sumLiteral) sg
  | .triple sg => ⟨mapLaw (draws b D.bits_pos) (hit literal sumLiteral sg),if sg then 1/4 else 3/4,by cases sg <;> norm_num⟩
  | .ordinary j =>
    let T := D.test j
    ⟨mapLaw (ordinaryDraw T) (fun x => T.event x.1 x.2),1/(2:ℝ)^T.arity,
      ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩⟩

theorem tuple_order {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b)
    (opposite : ∀ i a y, L i (!a) y=true → L i a y=false) (sg : Bool) (i : Fin 4) (x) (y) :
    (endpoints D L sg i x).1 y=true → (endpoints D L sg i x).2 y=true := by
  cases sg with
  | true =>
    intro h; change (decide (∀ t, L (D.query x.1 t) (target x.2 t) y=true))=true at h
    exact (of_decide_eq_true h) i
  | false =>
    intro h
    suffices no : decide (∀ t, L (D.query x.1 t) (target x.2 t) y=true)=false by
      change (Bool.not (decide (∀ t, L (D.query x.1 t) (target x.2 t) y=true))) = true; rw [no]; rfl
    apply decide_eq_false; intro all; exact Bool.noConfusion ((all i).symm.trans (opposite _ _ _ h))

def fourOrder {b q : ℕ} (D : Four q) (L : Fin q → Bool → Predicate b)
    (opposite : ∀ i a y, L i (!a) y=true → L i a y=false) (sg : Bool) (i : Fin 4) : PairType b :=
  fromSamples (draw D) (endpoints D L sg i) (fun right => if right=sg then 1/2 else if sg then 1/8 else 7/8)
    (fun right => by cases right <;> cases sg <;> norm_num) (tuple_order D L opposite sg i)

theorem lit_opposite {b : ℕ} (q : Fin b) (a : Bool) (y : Assignment b) : literal q (!a) y=true → literal q a y=false := by
  cases a <;> cases eq : y q <;> simp [literal,eq]

theorem sum_opposite {b : ℕ} (q : Fin (b*b)) (a : Bool) (y : Assignment b) :
    sums sumLiteral q (!a) y=true → sums sumLiteral q a y=false := by
  cases a <;> simp [sums,sumLiteral]

theorem triple_order {b : ℕ} (sg : Bool) (i : Fin 3) (x : Sample b) (y : Assignment b) :
    (comparison literal sumLiteral sg i x).1 y=true → (comparison literal sumLiteral sg i x).2 y=true := by
  cases sg with
  | true =>
    intro h; change decide (∀ t, choose literal sumLiteral true t x y=true)=true at h
    exact (of_decide_eq_true h) i
  | false =>
    intro h
    suffices no : decide (∀ t, choose literal sumLiteral true t x y=true)=false by
      change (Bool.not (decide (∀ t, choose literal sumLiteral true t x y=true))) = true; rw [no]; rfl
    apply decide_eq_false; intro all; have atI := all i
    have opposite (j : Fin 3) (a : Bool) : lit literal sumLiteral x.1 j (!a) y=true → lit literal sumLiteral x.1 j a y=false := by
      fin_cases j
      · exact lit_opposite x.1.1 a y
      · exact lit_opposite x.1.2 a y
      · change sumLiteral x.1.1 x.1.2 (!a) y=true → sumLiteral x.1.1 x.1.2 a y=false
        cases a <;> simp [sumLiteral]
    exact Bool.noConfusion (atI.symm.trans (opposite i _ h))

def orderOf {b : ℕ} (D : BitSystem b) : Order D.count (fun j => (D.test j).arity) → PairType b
  | .tuple false sg i => fourOrder D.four literal lit_opposite sg i
  | .tuple true sg i => fourOrder (cross D.four) (sums sumLiteral) sum_opposite sg i
  | .triple sg i => fromSamples (draws b D.bits_pos) (comparison literal sumLiteral sg i)
      (fun right => if right=sg then 1/2 else if sg then 1/4 else 3/4)
      (fun right => by cases right <;> cases sg <;> norm_num) (triple_order sg i)
  | .ordinary ⟨j,i⟩ =>
    let T := D.test j
    fromSamples (ordinaryDraw T) (fun x => (T.event x.1 x.2,literal (T.query x.1 i) (x.2 i)))
      (fun right => if right then 1/2 else 1/(2:ℝ)^T.arity)
      (fun right => by cases right
                       · exact ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩
                       · norm_num)
      (fun x y yes => by
        simp only [Test.event,Bool.and_eq_true,decide_eq_true_eq] at yes
        change decide (y (T.query x.1 i)=x.2 i)=true
        exact decide_eq_true (congrFun yes.2.symm i))

def system {b : ℕ} (D : BitSystem b) := package (typeOf D) (orderOf D) rfl

structure Realization {b : ℕ} (D : BitSystem b) where
  anchor : Anchor (system D)
  honest_pos : 0 < (system D).honest
  honest_lt : (system D).honest < 1
  uniform : ∀ i, (system D).mix.weight i = 1/((system D).types:ℝ)
  evaluates : ∀ w, Perfect D w → ∀ i, mass ((system D).law i).weight (fun r => r w) = (system D).target i
  negative : ∀ (ζ η : ℝ), 0 ≤ ζ → ζ ≤ 1/10^8 →
    (∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*ζ < η) →
    (∀ y, ∃ j, η ≤ 1-(D.test j).accept y) → Nonempty (Checks (system D) ζ)

axiom build {b : ℕ} (D : BitSystem b) : Nonempty (Realization D)

end
end Lax641446.PrimitiveFamily
