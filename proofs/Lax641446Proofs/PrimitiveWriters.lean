import Lax641446.PrimitiveWriters
import Lax641446Proofs.ParityWriters

namespace Lax641446Proofs.PrimitiveWriters
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.DemandWriters
open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.FourCalibration
open Lax641446.TargetWriters Lax641446.DemandTemplate Lax641446.QuestionWriters
open Lax641446.PrimitiveFamily Lax641446.OrdinaryDecoding Lax641446.EntropyRounding
open Lax641446.TripleCalibration Lax641446.SumRectangles Lax641446.TagDichotomy
open Lax641446.PrimitiveWriters Lax641446.ScoreTestParameters Lax641446.PrimaryWriters
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax641446.TableWriters Lax641446.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n k b d l : ℕ} {ar : Fin n → ℕ} {x : BitString}

private def fixed (D : Draws l) (k : ℕ) (a : Bool) : Draws k where
  bits := D.bits
  count := D.count
  query := fun _ _ _ => 0
  test := fun _ _ => code (fun _ : Cube k => a)
  bits_time := D.bits_time
  count_time := D.count_time
  query_time := by
    intro i
    apply indexed_one
    intros
    exact UnaryFn.const 0
  test_time := by
    apply indexed_one
    intros
    exact UnaryFn.const _

private theorem fixed_read {D : Draws l} {draw : Fin d → Program b l} (read : Reads D x draw)
    (a : Bool) : Reads (fixed D k a) x (fun _ : Fin d => Lax641446.PrimitivePrograms.constP b k a) := by
  refine ⟨read.bits,read.count,?_,fun _ => rfl⟩
  intro s i
  change 0 = Lax641446.KeyWriters.name (none : Option (Fin b))
  rw [Lax641446.KeyWriters.name,←finSuccEquiv_zero,Equiv.symm_apply_apply]
  rfl

private theorem fixed_law {D : Draws 4} {B : BitSystem b} (h : Questions D x B.four.law B.four.query)
    (a : Bool) : Single (fixed D k a) x (certain (fun _ : Lax641446.RoundedScores.Assignment b => a)) := by
  obtain ⟨d,hd,e,_,r⟩ := h
  refine ⟨_,hd,_,fixed_read r a,law_eq _ _ (fun g => ?_)⟩
  unfold predicateLaw
  rw [mean_map]
  change mean (uniform (Fin d) _) (fun _ => g (fun _ => a)) = _
  simp [mean,certain,ite_mul,← Finset.sum_mul,Law.total]

private theorem anchored {P : Draws k} {L : Law (Predicate b)} (h : Single P x L) :
    Joint P (fixed P k true) x (anchorPair L) := by
  obtain ⟨d,hd,u,r,rfl⟩ := h
  refine ⟨_,hd,u,_,r,fixed_read r true,law_eq _ _ (fun g => ?_)⟩
  have hmean : ∀ M : Law (Predicate b), mean (anchorPair M) g = mean M (fun v => g (v,unitPred)) := by
    intro M
    simp [mean,anchorPair,Fintype.sum_prod_type,ite_mul]
  rw [hmean]
  unfold pairLaw predicateLaw
  rw [mean_map,mean_map]
  rfl

private def getPair {R : Draws k → Draws k → Prop} (h : ∃ P Q, R P Q) :=
  (h.choose,h.choose_spec.choose)

private theorem getSpec {R : Draws k → Draws k → Prop} (h : ∃ P Q, R P Q) :
    R (getPair h).1 (getPair h).2 := h.choose_spec.choose_spec

private def ord (D : Draws 4) (T : ∀ i, Draws (ar i)) (room : 8≤k) (fit : ∀ i, ar i≤k) :
    Order n ar → Draws k × Draws k
  | .tuple p sg i => getPair (Lax641446.ParityWriters.tuples D room p sg i)
  | .triple sg i => getPair (Lax641446.ParityWriters.triples D room sg i)
  | .ordinary ⟨j,i⟩ => getPair (Lax641446.TargetWriters.ordinary (T j) (fit j) i)

private def pick (sg : Bool) (E : Draws k × Draws k) := if sg then E.2 else E.1

private def typ (D : Draws 4) (T : ∀ i, Draws (ar i)) (room : 8≤k) (pos : ∀ i, 0<ar i)
    (fit : ∀ i, ar i≤k) : Name n → Draws k
  | .zero => fixed D k false
  | .one => fixed D k true
  | .literal p => (Lax641446.ParityWriters.literals D room p).choose
  | .tuple p sg => pick (!sg) (ord D T room fit (.tuple p sg 0))
  | .triple sg => pick (!sg) (ord D T room fit (.triple sg 0))
  | .ordinary j => (ord D T room fit (.ordinary ⟨j,⟨0,pos j⟩⟩)).1

private def node (D : Draws 4) (T : ∀ i, Draws (ar i)) (room : 8≤k) (pos : ∀ i, 0<ar i)
    (fit : ∀ i, ar i≤k) : Node n ar → Draws k
  | .inl j => typ D T room pos fit j
  | .inr (i,sg) => pick sg (ord D T room fit i)

private def edge (D : Draws 4) (T : ∀ i, Draws (ar i)) (room : 8≤k) (pos : ∀ i, 0<ar i)
    (fit : ∀ i, ar i≤k) : Arrow n ar → Draws k × Draws k
  | .inl j => ord D T room fit j
  | .inr i => let P := node D T room pos fit i
              (P,fixed P k true)

section
variable (D : Draws 4) (B : BitSystem b) (T : ∀ j, Draws (B.test j).arity)
    (room : 8≤k) (pos : ∀ j, 0<(B.test j).arity) (fit : ∀ j, (B.test j).arity≤k)
    (q : Questions D x B.four.law B.four.query) (h : ∀ j, Sampled (T j) x (B.test j))

include q h in
private theorem ord_law (i : Order B.count (fun j => (B.test j).arity)) :
    Joint (ord D T room fit i).1 (ord D T room fit i).2 x (orderOf B i).pair := by
  have hb : D.bits x=b := by obtain ⟨_,_,_,_,r⟩ := q; exact r.bits
  cases i with
  | tuple p sg i => exact getSpec (Lax641446.ParityWriters.tuples D room p sg i) B x q
  | triple sg i => exact getSpec (Lax641446.ParityWriters.triples D room sg i) B x hb
  | ordinary z =>
    obtain ⟨j,i⟩ := z
    obtain ⟨ar,d,hd,u,v,hu,hv,eq⟩ := getSpec (Lax641446.TargetWriters.ordinary (T j) (fit j) i) _ _ (h j)
    exact ⟨d,hd,u,v,hu,hv,eq⟩

include q h in
private theorem typ_law (i : Name B.count) :
    Single (typ D T room pos fit i) x (typeOf B i).law := by
  have hb : D.bits x=b := by obtain ⟨_,_,_,_,r⟩ := q; exact r.bits
  have law := ord_law D B T room fit q h
  cases i with
  | zero => exact fixed_law q false
  | one => exact fixed_law q true
  | literal p => exact (Lax641446.ParityWriters.literals D room p).choose_spec B x hb
  | tuple p sg =>
    have e := ParityWriters.project (law (.tuple p sg 0)) (!sg)
    refine Eq.mp (congrArg (Single _ x) (law_eq _ _ (fun g => ?_))) e
    cases p <;> cases sg <;>
      simp only [typeOf,Lax641446.PrimitiveFamily.orderOf,fourOrder,fromSamples,tuples,mean_map,Lax641446.FourCalibration.endpoints,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  | triple sg =>
    have e := ParityWriters.project (law (.triple sg 0)) (!sg)
    refine Eq.mp (congrArg (Single _ x) (law_eq _ _ (fun g => ?_))) e
    cases sg <;>
      simp only [typeOf,Lax641446.PrimitiveFamily.orderOf,fromSamples,mean_map,comparison,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  | ordinary j =>
    have e := ParityWriters.project (law (.ordinary ⟨j,⟨0,pos j⟩⟩)) false
    refine Eq.mp (congrArg (Single _ x) (law_eq _ _ (fun g => ?_))) e
    simp only [typeOf,Lax641446.PrimitiveFamily.orderOf,fromSamples,mean_map,Bool.false_eq_true,if_false]

include q h in
private theorem node_law (i : Node B.count (fun j => (B.test j).arity)) :
    Single (node D T room pos fit i) x (chooseType (typeOf B) (orderOf B) i).law := by
  cases i with
  | inl j => exact typ_law D B T room pos fit q h j
  | inr p =>
    obtain ⟨j,sg⟩ := p
    exact ParityWriters.project (ord_law D B T room fit q h j) sg

include q h in
private theorem edge_law (i : Arrow B.count (fun j => (B.test j).arity)) :
    Joint (edge D T room pos fit i).1 (edge D T room pos fit i).2 x
      (rawPair (typeOf B) (orderOf B) i) := by
  cases i with
  | inl j => exact ord_law D B T room fit q h j
  | inr p => exact anchored (node_law D B T room pos fit q h p)
end

/--
---
conclusion: Lax641446.PrimitiveWriters.primitive
---
Fix the readers by the number of ordinary tests and their arities.
A named type uses a constant, a literal, or the relevant marginal
of a joint sample. Additional types are the two endpoint laws.
An anchor comparison keeps the original seed and appends a constant
true endpoint. The two numberings are fixed across all formulas.
-/
theorem primitive (D : Draws 4) (T : ∀ i, Draws (ar i))
    (room : 8≤k) (pos : ∀ i, 0<ar i) (fit : ∀ i, ar i≤k) :
    ∃ (V : Fin (Fintype.card (Node n ar)) → Draws k)
      (U : Fin (Fintype.card (Arrow n ar)) → Draws k × Draws k),
      ∀ {b : ℕ} (B : BitSystem b) (x : BitString), Inputs D T B x →
        Covers V (system B) x ∧ Pairs U (system B) x := by
  refine ⟨fun i => node D T room pos fit (address.symm i),
    fun i => edge D T room pos fit (arrow.symm i),?_⟩
  rintro b B x ⟨q,e,h⟩
  subst n
  have a : ar = fun i => (B.test i).arity := funext fun i => (h i).choose.symm
  subst ar
  constructor
  · have good (i : Fin (system B).types) := node_law D B T room pos fit q h
      ((address (ar:=fun j => (B.test j).arity)).symm i)
    unfold Single at good
    choose sizes hd draw read law using good
    exact ⟨rfl,sizes,hd,draw,fun j => ⟨read j,law j⟩⟩
  · exact ⟨rfl,fun j => edge_law D B T room pos fit q h (arrow.symm j)⟩

/--
---
conclusion: Lax641446.PrimitiveWriters.primary
---
For every encoded formula replace the primary sampler by the
uniform mixture of these primitive readers and its independent
repetitions. The sampler reads exactly the common number of queries.
-/
theorem primary {C : Common} {mix lo up bd : ℝ} (D : Draws 4) (T : ∀ i, Draws (ar i))
    (room : 8≤k) (pos : ∀ i, 0<ar i) (fit : ∀ i, ar i≤k) (len : C.queries=C.length*k)
    (E : ∀ F, Presentation C mix lo up bd F) (h : ∀ F, Inputs D T (E F).D (encodeFormula F)) :
    ∃ (P : Draws C.queries) (E' : ∀ F, Presentation C mix lo up bd F),
      ∀ F, Reads P (encodeFormula F) (E' F).publicSeeds.primary ∧
        (E' F).bits=(E F).bits := by
  obtain ⟨V,U,good⟩ := Lax641446.PrimitiveWriters.primitive D T room pos fit
  have ht : 0<Fintype.card (Node n ar) := Fintype.card_pos_iff.mpr ⟨.inl .one⟩
  have cov (F : Formula) : Covers V (E F).M.system (encodeFormula F) := by
    rw [(E F).source]
    exact (good _ _ (h F)).1
  obtain ⟨P,E',law⟩ := Lax641446.PrimaryWriters.primary ht V len E cov
  exact ⟨P,E',fun F => ⟨(law F).1,(law F).2.1⟩⟩

end
end Lax641446Proofs.PrimitiveWriters
