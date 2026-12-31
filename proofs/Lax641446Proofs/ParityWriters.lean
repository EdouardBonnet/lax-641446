import Lax641446.ParityWriters
import Lax641446Proofs.QuestionWriters

namespace Lax641446Proofs.ParityWriters
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.DemandWriters
open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.FourCalibration
open Lax641446.TargetWriters Lax641446.DemandTemplate Lax641446.QuestionWriters
open Lax641446.PrimitiveFamily Lax641446.OrdinaryDecoding Lax641446.EntropyRounding
open Lax641446.TripleCalibration Lax641446.SumRectangles Lax641446.TagDichotomy
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k b : ℕ} {P Q : Draws k} {x : BitString}

theorem project {L : Law (Predicate b × Predicate b)} (h : Joint P Q x L) (sg : Bool) :
    Single (if sg then Q else P) x (mapLaw L (if sg then Prod.snd else Prod.fst)) := by
  obtain ⟨d,hd,u,v,hu,hv,rfl⟩ := h
  cases sg
  · refine ⟨d,hd,u,hu,law_eq _ _ (fun f => ?_)⟩
    simp only [predicateLaw,pairLaw,mean_map]; rfl
  · refine ⟨d,hd,v,hv,law_eq _ _ (fun f => ?_)⟩
    simp only [predicateLaw,pairLaw,mean_map]; rfl

theorem side {Y : Type} [Fintype Y] {L : Law Y} {u v : Y → Predicate b}
    (h : Joint P Q x (mapLaw L (fun p => (u p,v p)))) :
    Single P x (mapLaw L u) ∧ Single Q x (mapLaw L v) := by
  constructor
  · have hp := project h false
    suffices mapLaw (mapLaw L (fun p => (u p,v p))) Prod.fst = mapLaw L u by
      rw [← this]
      exact hp
    exact law_eq _ _ (fun f => by simp only [mean_map])
  · have hq := project h true
    suffices mapLaw (mapLaw L (fun p => (u p,v p))) Prod.snd = mapLaw L v by
      rw [← this]
      exact hq
    exact law_eq _ _ (fun f => by simp only [mean_map])

private theorem uniformPair {Y Z : Type} [Fintype Y] [Fintype Z] (hy : Nonempty Y) (hz : Nonempty Z) :
    joint (uniform Y hy) (uniform Z hz) = uniform (Y × Z) inferInstance := by
  apply law_eq
  intro f
  simp [mean,joint,uniform,one_div,mul_comm]

private theorem numbered (hb : 0<b) :
    mapLaw (joint (Lax641446.TripleCalibration.indices b hb) (Lax641446.TripleCalibration.indices b hb))
      finProdFinEquiv = Lax641446.TripleCalibration.indices (b*b) (Nat.mul_pos hb hb) := by
  unfold Lax641446.TripleCalibration.indices
  rw [uniformPair]
  apply law_eq
  intro f
  rw [mean_map]
  simp only [mean,uniform,Fintype.card_prod,Fintype.card_fin]
  exact finProdFinEquiv.sum_comp (fun t : Fin (b*b) => 1/(↑(b*b):ℝ)*f t)

/--
---
conclusion: Lax641446.ParityWriters.literals
---
A uniform index and bit give the ordinary literal law. Two independent
indices give exactly the uniform law on the numbered pairs, including
the diagonal. On that pair use the exclusive disjunction of the answers.
-/
theorem literals (D : Draws 4) (room : 8≤k) (paired : Bool) :
    ∃ P : Draws k, ∀ {b : ℕ} (B : BitSystem b) (x : BitString), D.bits x=b →
      Single P x (typeOf B (.literal paired)).law := by
  obtain ⟨I,hI⟩ := Lax641446.QuestionWriters.indices D
  cases paired
  · let f (a : Bool) (w : Cube 1) := decide (w 0 = a)
    obtain ⟨P,Q,h⟩ := Lax641446.QuestionWriters.endpoints I (by omega : 1≤k) f f
    exact ⟨P,fun B x hx => (side (h _ _ _ (hI x _ B.bits_pos hx))).1⟩
  · obtain ⟨II,hII⟩ := Lax641446.QuestionWriters.independent I
    let f (a : Bool) (w : Cube 2) := decide ((w 0 ^^ w 1) = a)
    obtain ⟨P,Q,h⟩ := Lax641446.QuestionWriters.endpoints II (by omega : 2≤k) f f
    refine ⟨P,?_⟩
    intro b B x hx
    have hp := (side (h _ _ _ (hII _ _ _ (hI x _ B.bits_pos hx)))).1
    change Single P x (bitLaw (Nat.mul_pos B.bits_pos B.bits_pos) (sums sumLiteral))
    unfold bitLaw
    rw [← numbered B.bits_pos]
    refine Eq.mp (congrArg (Single P x) (law_eq _ _ (fun g => ?_))) hp
    rw [mean_map,mean_map,mean_joint]
    conv_rhs => rw [mean_joint,mean_map]
    simp only [sums,Equiv.symm_apply_apply]
    rfl

private def fourPair (sg : Bool) (i : Fin 4) (t : EvenTargets) (v : Cube 4) :=
  let m := decide (∀ j, decide (v j = target t j) = true)
  let c := decide (v i = (if sg then target t i else !(target t i)))
  if sg then (m,c) else (c,!m)

private def xorList (w : Cube (4+4)) : Cube 4 :=
  fun j => w (Fin.castAdd 4 j) ^^ w (Fin.natAdd 4 j)

private theorem crossed (Z : Four b) (i : Fin 4) (sg : Bool)
    (p : Fin Z.seeds × Fin Z.seeds) (t : EvenTargets) :
    let r := Fin.append (Z.query p.1) (Z.query p.2)
    (fun w : Fin b → Bool => (fourPair sg i t (xorList (fun j => w (r j)))).1,
     fun w : Fin b → Bool => (fourPair sg i t (xorList (fun j => w (r j)))).2) =
    Lax641446.FourCalibration.endpoints (cross Z) (sums sumLiteral) sg i (finProdFinEquiv p,t) := by
  cases sg <;> apply Prod.ext <;> funext w <;>
    simp only [Lax641446.FourCalibration.endpoints,event,matchEvent,selected,conjunction,sums,cross,
      Equiv.symm_apply_apply,sumLiteral,fourPair,xorList,Fin.append_left,Fin.append_right,
      Bool.false_eq_true,if_true,if_false]

/--
---
conclusion: Lax641446.ParityWriters.tuples
---
Attach an even target to one tuple or two independent copies.
For a pair of tuples the four answers are sums of the corresponding
bits. Match and literal use the same target and share all questions.
-/
theorem tuples (D : Draws 4) (room : 8≤k) (paired sg : Bool) (i : Fin 4) :
    ∃ P Q : Draws k, ∀ {b : ℕ} (B : BitSystem b) (x : BitString), Questions D x B.four.law B.four.query →
      Joint P Q x (orderOf B (.tuple paired sg i)).pair := by
  cases paired
  · obtain ⟨P,Q,h⟩ := Lax641446.QuestionWriters.endpoints D (by omega : 4≤k)
      (fun t w => (fourPair sg i t w).1) (fun t w => (fourPair sg i t w).2)
    refine ⟨P,Q,?_⟩
    intro b B x hx
    cases sg <;> exact h _ _ _ hx
  · obtain ⟨E,hE⟩ := Lax641446.QuestionWriters.independent D
    obtain ⟨P,Q,h⟩ := Lax641446.QuestionWriters.endpoints E room
      (fun t w => (fourPair sg i t (xorList w)).1) (fun t w => (fourPair sg i t (xorList w)).2)
    refine ⟨P,Q,?_⟩
    intro b B x hx
    have hp := h _ _ _ (hE _ _ _ hx)
    change Joint P Q x (mapLaw (draw (cross B.four)) (Lax641446.FourCalibration.endpoints
      (cross B.four) (sums sumLiteral) sg i))
    refine Eq.mp (congrArg (Joint P Q x) (law_eq _ _ (fun g => ?_))) hp
    unfold draw
    rw [mean_map,mean_map,mean_joint]
    conv_rhs => rw [mean_joint]; unfold cross; rw [mean_map]
    exact congrArg (mean _) (funext fun p => congrArg (mean _) (funext fun t =>
      congrArg g (crossed B.four i sg p t)))

private def triplePair (sg : Bool) (i : Fin 3) (t : Bool × Bool) (w : Cube 2) :=
  let p : Sample 2 := ((0,1),t)
  ((comparison literal sumLiteral sg i p).1 w,(comparison literal sumLiteral sg i p).2 w)

private theorem tripleRead (p : Fin b × Fin b) (t : Bool × Bool) (sg : Bool) (i : Fin 3) :
    let r := Fin.append (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2)
    (fun w : Fin b → Bool => (triplePair sg i t (fun j => w (r j))).1,
     fun w : Fin b → Bool => (triplePair sg i t (fun j => w (r j))).2) =
    comparison literal sumLiteral sg i (p,t) := by
  let r := Fin.append (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2)
  have eq (j : Fin 3) (a : Bool) (w : Fin b → Bool) :
      Lax641446.TripleCalibration.lit literal sumLiteral (0,1) j a (fun u => w (r u)) =
      Lax641446.TripleCalibration.lit literal sumLiteral p j a w := by
    fin_cases j <;> rfl
  unfold r at eq
  cases sg <;> apply Prod.ext <;> funext w <;>
    simp only [triplePair,comparison,hit,conjunction,Lax641446.TripleCalibration.choose,
      eq,Bool.false_eq_true,if_true,if_false]

/--
---
conclusion: Lax641446.ParityWriters.triples
---
Use two uniform indices and two independent target bits. The third
answer and its target are determined by the first two. Reading the
indices separately allows the two sampled positions to coincide.
-/
theorem triples (D : Draws 4) (room : 8≤k) (sg : Bool) (i : Fin 3) :
    ∃ P Q : Draws k, ∀ {b : ℕ} (B : BitSystem b) (x : BitString), D.bits x=b →
      Joint P Q x (orderOf B (.triple sg i)).pair := by
  obtain ⟨I,hI⟩ := Lax641446.QuestionWriters.indices D
  obtain ⟨II,hII⟩ := Lax641446.QuestionWriters.independent I
  obtain ⟨P,Q,h⟩ := Lax641446.QuestionWriters.endpoints II (by omega : 2≤k)
    (fun t w => (triplePair sg i t w).1) (fun t w => (triplePair sg i t w).2)
  refine ⟨P,Q,?_⟩
  intro b B x hx
  have hp := h _ _ _ (hII _ _ _ (hI x _ B.bits_pos hx))
  change Joint P Q x (mapLaw (draws b B.bits_pos) (comparison literal sumLiteral sg i))
  unfold draws
  rw [uniformPair (Y:=Bool) (Z:=Bool)]
  refine Eq.mp (congrArg (Joint P Q x) ?_) hp
  apply congrArg (mapLaw _)
  exact funext fun p => tripleRead p.1 p.2 sg i

end
end Lax641446Proofs.ParityWriters
