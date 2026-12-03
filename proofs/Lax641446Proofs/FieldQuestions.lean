import Lax641446.FieldQuestions
import Lax641446Proofs.CleanRelations
import Mathlib.Tactic

namespace Lax641446Proofs.FieldQuestions
open Lax641446.FieldQuestions Lax641446.MaskedParity Lax641446.ExteriorSelection
open Lax641446.FourCalibration Lax641446.EntropyRounding Lax641446.CleanRelations Lax641446.QuadraticLines
open Lax641446.OrdinaryDecoding Lax641446.FiniteWeights Lax641446.LineSupport
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration Lax641446Proofs.CleanRelations
open scoped Classical BigOperators
noncomputable section

theorem word_injective {K : Type} [Field K] (ℓ : K →+ ZMod 2) (nontrivial : ∃ v, ℓ v ≠ 0) : Function.Injective (word ℓ) := by
  intro u v same; by_contra rel
  obtain ⟨c,hc⟩ := nontrivial
  have cn : c ≠ 0 := fun z => hc (by simp [z])
  let m := Units.mk0 (c/(u-v)) (div_ne_zero cn (sub_ne_zero.mpr rel))
  have val : (m:K)*(u-v)=c := div_mul_cancel₀ _ (sub_ne_zero.mpr rel)
  have bits := congrFun same m
  have oneBit : ∀ i j : ZMod 2, decide (i≠0)=decide (j≠0) → i=j := by decide
  have equal := oneBit _ _ bits
  apply hc; rw [← val,mul_sub,map_sub,equal,sub_self]

theorem decode_word {K : Type} [Field K] (ℓ : K →+ ZMod 2) (nontrivial : ∃ v, ℓ v≠0) (z : K) :
    decode ℓ (word ℓ z) = z := by
  let h : ∃ v, word ℓ v = word ℓ z := ⟨z,rfl⟩
  rw [decode,dif_pos h]; exact word_injective ℓ nontrivial h.choose_spec

variable {b : ℕ} (P : Presentation b)

/--
---
conclusion: Lax641446.FieldQuestions.line_uniform
---
For fixed direction and time, translation permutes the uniform base.
-/
theorem line_uniform : Uniform P (lineTest P) := by
  intro i g
  let ix := Fintype.equivFin (P.space × P.space)
  let t := (Fintype.equivFin P.K).symm i
  let raw := joint (uniform P.space inferInstance) P.directions
  change mean (Lax641446.PrefixLaws.mapLaw raw ix) (fun e => g ((ix.symm e).1 + t • (ix.symm e).2)) = _
  rw [mean_map]; simp only [Equiv.symm_apply_apply,raw,mean_joint]
  rw [mean_swap]; apply (mean_congr _ (fun h _ => ?_)).trans (mean_const P.directions _)
  rw [mean_uniform]; exact Fintype.expect_equiv (Equiv.addRight (t • h)) _ _ (fun _ => rfl)

/--
---
conclusion: Lax641446.FieldQuestions.line_rejection
---
Enumerating the entire time field makes the tested relation exactly the
existence of one quadratic on the sampled line.
-/
theorem line_rejection (f : P.space → P.K) : rejection P (lineTest P) f = failure P.directions f := by
  unfold rejection eventProb; rw [lineTest,mean_map]
  simp only [Equiv.symm_apply_apply,mean_joint,mean_uniform]
  simp only [Lax641446.CleanRelations.failure,eventProb,Line]
  apply Finset.expect_congr rfl; intro x _; apply mean_congr; intro h _
  by_cases ok : ∃ p : Polynomial P.K, p.natDegree ≤ 2 ∧ ∀ a : P.K, p.eval a = f (x+a • h) <;> simp [ok]

/--
---
conclusion: Lax641446.FieldQuestions.line_accepts
---
A positive-probability line seed has a direction of positive weight. Its
full list of time evaluations therefore has the promised polynomial.
-/
theorem line_accepts (f : P.space → P.K) (lines : ∀ x h, 0 < P.directions.weight h → Line f x h)
    (e : Fin (lineTest P).seeds) (pos : 0 < (lineTest P).law.weight e) :
    (lineTest P).check e (fun i => f ((lineTest P).query e i)) := by
  let ix := Fintype.equivFin (P.space × P.space)
  let s := ix.symm e
  have eq : (lineTest P).law.weight e = (uniform _ inferInstance).weight s.1 * P.directions.weight s.2 :=
    map_equiv_weight _ ix e
  have good : 0 < P.directions.weight s.2 := by
    by_contra! le; have zero := le_antisymm le (P.directions.nonnegative s.2)
    rw [eq,zero,mul_zero] at pos; exact (lt_irrefl _ pos)
  obtain ⟨p,deg,vals⟩ := lines s.1 s.2 good
  refine ⟨p,deg,fun t => ?_⟩
  simpa only [lineTest,Equiv.symm_apply_apply,s,ix] using vals t

/--
---
conclusion: Lax641446.FieldQuestions.marginal
---
At a fixed query slot the field position is uniform and its mask is fixed.
Its mass is bounded by the sum over all masks, which is the number of
nonzero masks times the fraction of the full bit-position space.
-/
theorem marginal (ℓ : P.K →+ ZMod 2) (T : Questions P) (unif : Uniform P T)
    (i : Fin (binary P ℓ T).arity) (f : Fin b → Bool) :
    (binary P ℓ T).queryMass i f ≤ (Fintype.card P.Kˣ:ℝ)*fraction f := by
  let slot := (Fintype.equivFin (Fin T.arity × P.Kˣ)).symm i
  let F (x : P.space) (m : P.Kˣ) := indicator (f (P.label (x,m)))
  change mean T.law (fun e => F (T.query e slot.1) slot.2) ≤ _
  rw [unif slot.1 (fun x => F x slot.2),Fintype.expect_eq_sum_div_card]
  have bound : (∑ x, F x slot.2) ≤ ∑ x, ∑ m, F x m := Finset.sum_le_sum (fun x _ =>
    Finset.single_le_sum (s:=Finset.univ) (fun m _ => by unfold F indicator; split <;> norm_num) (Finset.mem_univ slot.2))
  have sum : (∑ x, ∑ m, F x m) = ∑ i, indicator (f i) := by
    rw [← Fintype.sum_prod_type (f:=fun s : P.space × P.Kˣ => F s.1 s.2)]
    exact Equiv.sum_comp P.label (fun i => indicator (f i))
  have pop : b = Fintype.card P.space * Fintype.card P.Kˣ := by
    simpa only [Fintype.card_fin,Fintype.card_prod] using (Fintype.card_congr P.label).symm
  refine (div_le_div_of_nonneg_right (bound.trans_eq sum) (by positivity)).trans_eq ?_
  unfold fraction; rw [show (b:ℝ)=(Fintype.card P.space:ℝ)*Fintype.card P.Kˣ by exact_mod_cast pop]
  field_simp

theorem bit_answer (ℓ : P.K →+ ZMod 2) (T : Questions P) (y : Fin b → Bool) (e : Fin T.seeds) :
    (binary P ℓ T).passes e ((binary P ℓ T).answers y e) = true ↔
    (∀ i, ∃ z, word ℓ z = fun m => y (P.label (T.query e i,m))) ∧
    T.check e (fun i => decodedOracle P ℓ y (T.query e i)) := by
  simp only [binary,Test.answers,Equiv.symm_apply_apply,decide_eq_true_eq,decodedOracle]

/--
---
conclusion: Lax641446.FieldQuestions.decode_rejection
---
An accepting bit-test seed certifies the complete mask encodings at its
queried positions and its field relation. All queries use the same decoded oracle.
-/
theorem decode_rejection (ℓ : P.K →+ ZMod 2) (T : Questions P) (y : Fin b → Bool) :
    rejection P T (decodedOracle P ℓ y) ≤ 1-(binary P ℓ T).accept y := by
  let B := binary P ℓ T
  let result (e : Fin T.seeds) := B.passes e (B.answers y e)
  have cover : rejection P T (decodedOracle P ℓ y) ≤ eventProb T.law (fun e => result e = false) := by
    apply prob_mono; intro e no; by_contra! yes
    exact no ((bit_answer P ℓ T y e).mp (Bool.eq_true_of_not_eq_false yes)).2
  have comp : eventProb T.law (fun e => result e = false) + B.accept y = 1 := by
    change mean T.law _ + mean T.law (fun e => indicator (result e))=1
    rw [← mean_add]; apply (mean_congr _ (fun e _ => ?_)).trans (mean_const _ 1)
    cases eq : result e <;> simp [eq,indicator]
  change _ ≤ 1-B.accept y
  linarith only [comp,cover]

/--
---
conclusion: Lax641446.FieldQuestions.encode_accepts
---
Every complete mask vector of an honest field oracle has a unique preimage
under its nontrivial additive bit map, so an accepting field relation passes
the public binary test as well.
-/
theorem encode_accepts (ℓ : P.K →+ ZMod 2) (nontrivial : ∃ v, ℓ v ≠ 0) (T : Questions P)
    (f : P.space → P.K) (e : Fin T.seeds) (yes : T.check e (fun i => f (T.query e i))) :
    (binary P ℓ T).passes e ((binary P ℓ T).answers (P.encode ℓ f) e) = true := by
  have enc (x : P.space) : (fun m => P.encode ℓ f (P.label (x,m))) = word ℓ (f x) := by
    funext m; simp [Presentation.encode,word]
  apply (bit_answer P ℓ T _ e).mpr; refine ⟨fun i => ⟨f _,(enc _).symm⟩,?_⟩
  simpa only [decodedOracle,enc,decode_word ℓ nontrivial] using yes

/--
---
conclusion: Lax641446.FieldQuestions.perturb
---
If changing the oracle turns an accepting seed into a rejected one, some
queried field value changed. A union bound and the uniformity of every slot
bound the additional rejection even when queries repeat.
-/
theorem perturb (T : Questions P) (unif : Uniform P T) (f g : P.space → P.K) :
    rejection P T g ≤ rejection P T f +
      T.arity*density (Finset.univ.filter (fun x => g x≠f x)) := by
  let changed (i : Fin T.arity) (e : Fin T.seeds) := g (T.query e i) ≠ f (T.query e i)
  let fail (e : Fin T.seeds) := ¬T.check e (fun i => f (T.query e i))
  have cover : rejection P T g ≤ eventProb T.law (fun e => fail e ∨ ∃ i, changed i e) := by
    apply prob_mono; intro e ng; by_contra! none
    have same : (fun i => g (T.query e i)) = (fun i => f (T.query e i)) := funext (fun i => by simpa [changed] using none.2 i)
    exact ng (same.symm ▸ (not_not.mp none.1))
  have each (i : Fin T.arity) : eventProb T.law (changed i) = density (Finset.univ.filter (fun x => g x≠f x)) := by
    unfold eventProb changed
    trans (𝔼 x, if g x≠f x then (1:ℝ) else 0)
    · refine (mean_congr _ (g:=fun e => if g (T.query e i) ≠ f (T.query e i) then 1 else 0) (fun e _ => ?_)).trans
        (unif i (fun x => if g x≠f x then 1 else 0))
      by_cases eq : g (T.query e i) = f (T.query e i) <;> simp [eq]
    rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
    unfold density; congr 2
  refine cover.trans ((prob_or _ _ _).trans (add_le_add le_rfl ((prob_any _ changed).trans ?_)))
  simp [each,nsmul_eq_mul]

end
end Lax641446Proofs.FieldQuestions
