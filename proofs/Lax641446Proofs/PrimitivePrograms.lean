import Lax641446.PrimitivePrograms
import Lax641446Proofs.FiniteSeedLaws
import Lax641446Proofs.FourCalibration

namespace Lax641446Proofs.PrimitivePrograms
open Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.ExteriorSelection
open Lax641446.PrefixLaws Lax641446.PrimitiveFamily Lax641446.PrimitivePrograms
open Lax641446.EntropyRounding Lax641446.FourCalibration Lax641446.TagDichotomy Lax641446.TripleCalibration
open Lax641446Proofs.PrefixLaws
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.PrimitivePrograms.operations
---
A padded name is the original name on the embedded index. Taking the
original answers from the padded list preserves the Boolean test.
-/
theorem operations {b k n : ℕ} (P : Program b k) (le : k ≤ n) (w : Assignment b) :
    (pad P le).eval w = P.eval w := by
  dsimp only [Program.eval,pad]
  apply congrArg P.test
  funext i
  simp [restrictBits,Fin.castLE,i.isLt]

/--
---
conclusion: Lax641446.PrimitivePrograms.combine
---
Index the concatenated list by its program and local question.
Restricting an assignment to this block gives precisely that
program's answers, including repeated positions and padding.
-/
theorem combine {b k n : ℕ} (P : Fin n → Program b k) (f : Cube n → Bool) (w : Assignment b) :
    (together P f).eval w = f (fun i => (P i).eval w) := by
  dsimp only [Program.eval,together]
  apply congrArg f
  funext i
  apply congrArg (P i).test
  funext q
  simp only [restrictBits,Equiv.symm_apply_apply]

theorem law_eq {A : Type} [Fintype A] (P Q : Law A)
    (eq : ∀ f : A → ℝ, mean P f = mean Q f) : P=Q := by
  have weights : P.weight=Q.weight := by
    funext a
    simpa [mean,mul_ite] using eq (fun x => if x=a then 1 else 0)
  cases P; cases Q; congr

open Lax641446.FiniteSeedLaws Lax641446Proofs.FiniteSeedLaws

private theorem forget {A E : Type} [Fintype A] [Fintype E] {req : Prop} {read : E → A} {P : Law A}
    (hp : sampledFrom req read P) : bounded read P := by
  obtain ⟨Q,eq,_⟩ := hp
  exact ⟨Q,eq⟩

private theorem rational_cross {q : ℕ} (D : Four q) (h : RationalLaw D.law) : RationalLaw (Lax641446.SumRectangles.cross D).law :=
  rational_map (rational_joint h h) _

private theorem rational_triple (b : ℕ) (pos : 0<b) : RationalLaw (draws b pos) :=
  rational_joint (rational_joint (rational_uniform _ _) (rational_uniform _ _)) (rational_joint (rational_uniform _ _) (rational_uniform _ _))

private theorem rational_product {A : Type} [Fintype A] {n : ℕ} {Q : Fin n → Law A} (h : ∀ i, RationalLaw (Q i)) :
    RationalLaw (sampled Q) := by
  intro x
  change (∏ j, (Q j).weight (x j)) ∈ rationalField
  exact rationalField.prod_mem fun j _ => h j (x j)

private theorem seed {A E Z : Type} [Fintype A] [Fintype E] [Fintype Z] {req : Prop}
    (read : E → A) (P : Law Z) (f : Z → A) (v : Z → E) (eq : ∀ z, read (v z)=f z) (keep : req → RationalLaw P) :
    sampledFrom req read (mapLaw P f) := by
  refine ⟨mapLaw P v,law_eq _ _ (fun g => ?_),fun h => rational_map (keep h) v⟩
  simp only [mean_map,eq]

private theorem constant {A E : Type} [Fintype A] [Fintype E] {req : Prop} (read : E → A) (v : E) :
    sampledFrom req read (certain (read v)) := by
  refine ⟨certain v,law_eq _ _ (fun g => ?_),?_⟩
  · rw [mean_map]; simp [mean,certain,ite_mul]
  · intro _ z; change (if v=z then (1:ℝ) else 0) ∈ rationalField
    split <;> first | exact rationalField.one_mem | exact rationalField.zero_mem

private theorem mapped {A E B T : Type} [Fintype A] [Fintype E] [Fintype B] [Fintype T] {req : Prop}
    {read : E → A} {read' : T → B} {P : Law A} (ok : sampledFrom req read P)
    (f : A → B) (v : E → T) (eq : ∀ e, read' (v e)=f (read e)) : sampledFrom req read' (mapLaw P f) := by
  obtain ⟨Q,rfl,hQ⟩ := ok
  refine ⟨mapLaw Q v,law_eq _ _ (fun g => ?_),fun h => rational_map (hQ h) v⟩
  simp only [mean_map,eq]

private theorem lit {b : ℕ} (i : Fin b) (a : Bool) :
    (literal i a).eval = Lax641446.OrdinaryDecoding.literal i a := rfl
private theorem pair {b : ℕ} (i j : Fin b) (a : Bool) :
    (pairLiteral i j a).eval = Lax641446.OrdinaryDecoding.sumLiteral i j a := rfl
private theorem ord {b : ℕ} (T : Lax641446.OrdinaryDecoding.Test b) (e : Fin T.seeds) (a : Cube T.arity) :
    (ordinary T e a).eval = T.event e a := rfl

private def eventP {b q : ℕ} (D : Four q) (L : Fin q → Bool → Program b 2) (sg : Bool)
    (x : Fin D.seeds × EvenTargets) : Program b 8 :=
  together (fun i => L (D.query x.1 i) (target x.2 i))
    (fun v => if sg then decide (∀ i, v i=true) else !(decide (∀ i, v i=true)))
private theorem ev {b q : ℕ} (D : Four q) (L : Fin q → Bool → Program b 2)
    (R : Fin q → Bool → Predicate b) (h : ∀ i a, (L i a).eval=R i a)
    (sg : Bool) (x : Fin D.seeds × EvenTargets) : (eventP D L sg x).eval = event D R sg x := by
  funext w
  unfold eventP
  rw [Lax641446.PrimitivePrograms.combine]
  cases sg <;> simp [event,matchEvent,conjunction,h]

private def tripleP {b : ℕ} (i : Fin 3) (x : Sample b) (sg : Bool) : Program b 2 :=
  ![literal x.1.1,literal x.1.2,pairLiteral x.1.1 x.1.2] i (if sg then bits x.2 i else !(bits x.2 i))
private theorem tr {b : ℕ} (i : Fin 3) (x : Sample b) (sg : Bool) :
    (tripleP i x sg).eval = choose Lax641446.OrdinaryDecoding.literal Lax641446.OrdinaryDecoding.sumLiteral sg i x := by
  fin_cases i <;> rfl
private def tripleEvent {b : ℕ} (sg : Bool) (x : Sample b) : Program b 6 :=
  together (fun i => tripleP i x true)
    (fun v => if sg then decide (∀ i, v i=true) else !(decide (∀ i, v i=true)))
private theorem te {b : ℕ} (sg : Bool) (x : Sample b) :
    (tripleEvent sg x).eval = hit Lax641446.OrdinaryDecoding.literal Lax641446.OrdinaryDecoding.sumLiteral sg x := by
  funext w
  unfold tripleEvent
  rw [Lax641446.PrimitivePrograms.combine]
  cases sg <;> simp [hit,conjunction,tr]

private theorem pad_eq {b k n : ℕ} (P : Program b k) (le : k ≤ n) : (pad P le).eval=P.eval :=
  funext (Lax641446.PrimitivePrograms.operations P le)

private theorem types {b k : ℕ} (D : BitSystem b) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k)
    (n : Name D.count) : sampledFrom (Input D) (Program.eval (b := b) (k := k)) (typeOf D n).law := by
  cases n with
  | zero => exact constant _ (constP b k false)
  | one => exact constant _ (constP b k true)
  | literal p =>
    cases p
    · exact seed _ _ _ (fun v => pad (literal v.1 v.2) (by omega)) (fun _ => (pad_eq ..).trans (lit ..))
        (fun _ => rational_joint (rational_uniform _ _) (rational_uniform _ _))
    · exact seed _ _ _ (fun v => pad (pairLiteral (finProdFinEquiv.symm v.1).1 (finProdFinEquiv.symm v.1).2 v.2) (by omega))
        (fun _ => (pad_eq ..).trans (pair ..))
        (fun _ => rational_joint (rational_uniform _ _) (rational_uniform _ _))
  | tuple p sg =>
    cases p
    · exact seed _ _ _ (fun x => pad (eventP D.four literal sg x) room)
        (fun x => (pad_eq ..).trans (ev _ _ _ lit _ x))
        (fun h => rational_joint (Lax641446.FiniteSeedLaws.bit_laws D h).1 (rational_uniform _ _))
    · let L : Fin (b*b) → Bool → Program b 2 := fun i a => pairLiteral (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 a
      exact seed _ _ _ (fun x => pad (eventP (Lax641446.SumRectangles.cross D.four) L sg x) room)
        (fun x => (pad_eq ..).trans (ev _ _ _ (fun i a => pair ..) _ x))
        (fun h => rational_joint (rational_cross _ (Lax641446.FiniteSeedLaws.bit_laws D h).1) (rational_uniform _ _))
  | triple sg =>
    exact seed _ _ _ (fun x => pad (tripleEvent sg x) (by omega)) (fun x => (pad_eq ..).trans (te sg x)) (fun _ => rational_triple _ _)
  | ordinary j =>
    exact seed _ _ _ (fun x => pad (ordinary (D.test j) x.1 x.2) (fits j))
      (fun x => (pad_eq ..).trans (ord _ x.1 x.2)) (fun h => rational_joint ((Lax641446.FiniteSeedLaws.bit_laws D h).2 j) (rational_uniform _ _))

private def orderedPair {α : Type} (sg : Bool) (a b : α) := if sg then (a,b) else (b,a)

private theorem readPair {b k : ℕ} (sg : Bool) (A B : Program b k) :
    pairEval (orderedPair sg A B) = orderedPair sg A.eval B.eval := by cases sg <;> rfl

private theorem four_pair {b q k : ℕ} {req : Prop} (D : Four q) (L : Fin q → Bool → Program b 2)
    (R : Fin q → Bool → Predicate b) (h : ∀ i a, (L i a).eval = R i a) (room : 8 ≤ k)
    (sg : Bool) (i : Fin 4) (law : req → RationalLaw D.law) : sampledFrom req (pairEval (b := b) (k := k))
      (mapLaw (draw D) (endpoints D R sg i)) := by
  let small : 2 ≤ k := by omega
  let sel (x : Fin D.seeds × EvenTargets) := L (D.query x.1 i) (if sg then target x.2 i else !(target x.2 i))
  refine seed _ _ _ (fun x => orderedPair sg (pad (eventP D L sg x) room) (pad (sel x) small)) ?_ (fun h => rational_joint (law h) (rational_uniform _ _))
  intro x
  rw [readPair,pad_eq,pad_eq,ev _ _ _ h]
  simp only [sel,h,selected,endpoints,orderedPair]

private theorem orders {b k : ℕ} (D : BitSystem b) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k)
    (o : Order D.count (fun j => (D.test j).arity)) :
    sampledFrom (Input D) (pairEval (b := b) (k := k)) (orderOf D o).pair := by
  cases o with
  | tuple paired sg i =>
    cases paired
    · exact four_pair D.four literal _ lit room sg i (fun h => (Lax641446.FiniteSeedLaws.bit_laws D h).1)
    · let L : Fin (b*b) → Bool → Program b 2 := fun i a => pairLiteral (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 a
      exact four_pair (Lax641446.SumRectangles.cross D.four) L _ (fun i a => pair ..) room sg i
        (fun h => rational_cross _ (Lax641446.FiniteSeedLaws.bit_laws D h).1)
  | triple sg i =>
    refine seed _ _ _ (fun x => orderedPair sg (pad (tripleEvent sg x) (by omega))
      (pad (tripleP i x sg) (by omega))) ?_ (fun _ => rational_triple _ _)
    intro x
    rw [readPair,pad_eq,pad_eq,te,tr]
    rfl
  | ordinary v =>
    obtain ⟨j,i⟩ := v
    let T := D.test j
    exact seed _ _ _ (fun x => (pad (ordinary T x.1 x.2) (fits j),pad (literal (T.query x.1 i) (x.2 i)) (by omega)))
      (fun x => by simp [pairEval,pad_eq,ord,lit,T]) (fun h => rational_joint ((Lax641446.FiniteSeedLaws.bit_laws D h).2 j) (rational_uniform _ _))

/--
---
conclusion: Lax641446.PrimitivePrograms.primitive_seeds
---
Realize each public seed by the actual literal, parity or ordinary-test
program. A paired sample evaluates both programs on that same seed.
Project the paired programs for endpoint marginals, and append a
constant true program for anchor comparisons. Pushing forward yields
each specified predicate law and joint ordered law.
-/
theorem primitive_seeds {b k : ℕ} (D : BitSystem b) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    (∀ i, sampledFrom (Input D) (Program.eval (b := b) (k := k)) ((system D).law i)) ∧
    (∀ j, sampledFrom (Input D) (pairEval (b := b) (k := k)) ((system D).pair j)) := by
  let P := typeOf D
  let E := orderOf D
  have node (s : Node D.count (fun j => (D.test j).arity)) :
      sampledFrom (Input D) (Program.eval (b := b) (k := k)) (chooseType P E s).law := by
    rcases s with n | ⟨j,sg⟩
    · exact types D room fits n
    · cases sg
      · exact mapped (orders D room fits j) Prod.fst Prod.fst (fun _ => rfl)
      · exact mapped (orders D room fits j) Prod.snd Prod.snd (fun _ => rfl)
  refine ⟨fun i => node (address.symm i),?_⟩
  intro j
  change sampledFrom (Input D) _ (rawPair P E (arrow.symm j))
  cases arrow.symm j with
  | inl o => exact orders D room fits o
  | inr v =>
    let A := (chooseType P E v).law
    have anchor : anchorPair A = mapLaw A (fun r => (r,unitPred)) := by
      apply law_eq
      intro f
      rw [mean_map]
      simp [mean,anchorPair,Fintype.sum_prod_type,ite_mul]
    change sampledFrom (Input D) _ (anchorPair A)
    rw [anchor]
    exact mapped (node v) (fun r => (r,unitPred)) (fun p => (p,constP b k true)) (fun _ => rfl)

private theorem weights_equal {A : Type} [Fintype A] (P Q : Law A) (h : ∀ x, P.weight x=Q.weight x) : P=Q := by
  exact law_eq _ _ fun f => by simp [mean,h]

theorem products {A E : Type} [Fintype A] [Fintype E] {n : ℕ} (Q : Fin n → Law E) (read : E → A) :
    mapLaw (sampled Q) (fun x i => read (x i)) = sampled (fun i => mapLaw (Q i) read) := by
  apply weights_equal
  intro y
  simp only [mapLaw,sampled]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq : (fun i => read (x i)) = y
  · simp [congrFun eq]
  · obtain ⟨i,hi⟩ : ∃ i, read (x i) ≠ y i := by by_contra! h; exact eq (funext h)
    rw [if_neg eq,Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]

private theorem pairs {A B E T : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype T]
    (P : Law E) (Q : Law T) (g : E → A) (h : T → B) :
    mapLaw (joint P Q) (fun z => (g z.1,h z.2)) = joint (mapLaw P g) (mapLaw Q h) := by
  apply law_eq
  intro f
  simp only [mean_map,Lax641446Proofs.FourCalibration.mean_joint]

private def blend {A I : Type} [Fintype A] [Fintype I] (P : Law I) (Q : I → Law A) : Law A where
  weight a := ∑ i, P.weight i*(Q i).weight a
  nonnegative a := Finset.sum_nonneg fun i _ => mul_nonneg (P.nonnegative _) ((Q i).nonnegative _)
  total := by rw [Finset.sum_comm]; simp only [←Finset.mul_sum,Law.total,mul_one]

private theorem blend_mean {A I : Type} [Fintype A] [Fintype I] (P : Law I) (Q : I → Law A) (f : A → ℝ) :
    mean (blend P Q) f = mean P (fun i => mean (Q i) f) := by
  simp only [mean,blend,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private theorem blend_bounded {A E I : Type} [Fintype A] [Fintype E] [Fintype I] {req : Prop} (read : E → A)
    (P : Law I) (Q : I → Law A) (h : ∀ i, sampledFrom req read (Q i)) (hP : req → RationalLaw P) :
    sampledFrom req read (blend P Q) := by
  choose R hR rat using h
  refine ⟨blend P R,law_eq _ _ (fun f => ?_),fun hr z => rationalField.sum_mem (fun i _ => rationalField.mul_mem (hP hr i) (rat i hr z))⟩
  simp only [mean_map,blend_mean,←hR,mean_map]

private def conjP {b k n : ℕ} (x : Fin n → Program b k) :=
  together x (fun v => decide (∀ i, v i = true))

private theorem conj_read {b k n : ℕ} (x : Fin n → Program b k) :
    (conjP x).eval = conjunction (fun i => (x i).eval) := by
  funext w; unfold conjP; rw [Lax641446.PrimitivePrograms.combine]; rfl

private theorem conjunctions {b k n : ℕ} {req : Prop} (P : Fin n → Law (Predicate b))
    (h : ∀ i, sampledFrom req (Program.eval (b := b) (k := k)) (P i)) :
    sampledFrom req (Program.eval (b := b) (k := n*k)) (mapLaw (sampled P) conjunction) := by
  choose Q hQ rat using h
  have eq : sampled P = mapLaw (sampled Q) (fun x i => (x i).eval) := by rw [products]; congr 1; funext i; exact (hQ i).symm
  rw [eq]
  exact mapped ⟨sampled Q,rfl,fun hr => rational_product (fun i => rat i hr)⟩ conjunction conjP conj_read

private theorem ordered_conjs {b k n : ℕ} {req : Prop} (A : Law (Predicate b × Predicate b)) (P : Fin n → Law (Predicate b))
    (hA : sampledFrom req (pairEval (b := b) (k := k)) A) (hP : ∀ i, sampledFrom req (Program.eval (b := b) (k := k)) (P i)) :
    sampledFrom req (pairEval (b := b) (k := (n+1)*k)) (mapLaw (joint A (sampled P))
      (fun z => (conjunction (Fin.cons z.1.1 z.2),conjunction (Fin.cons z.1.2 z.2)))) := by
  obtain ⟨A',rfl,ratA⟩ := hA
  choose Q hQ rat using hP
  have eq : sampled P = mapLaw (sampled Q) (fun x i => (x i).eval) := by rw [products]; congr 1; funext i; exact (hQ i).symm
  rw [eq,←pairs]
  apply mapped ⟨joint A' (sampled Q),rfl,fun hr => rational_joint (ratA hr) (rational_product (fun i => rat i hr))⟩ _ (fun z => (conjP (Fin.cons z.1.1 z.2), conjP (Fin.cons z.1.2 z.2)))
  intro z
  have eq' (R : Program b k) : (fun i : Fin (n+1) => Program.eval (Fin.cons (α := fun _ => Program b k) R z.2 i)) = Fin.cons (α := fun _ => Predicate b) R.eval (fun i => (z.2 i).eval) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  simp only [pairEval,conj_read,eq']

/--
---
conclusion: Lax641446.PrimitivePrograms.menu_seeds
---
Take independent program draws for the primitive factors in a
conjunction. Concatenating their lists gives the correct conjunction
with the stated bound on its arity. For an ordered pair both endpoints
use the same remaining factors and the same underlying paired seed.
This realizes every mode in the replacement experiment.
-/
theorem menu_seeds {b k : ℕ} (M : Tests b) (D : BitSystem b) (same : M.system = system D)
    (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    let t := M.context+1
    (∀ v, sampledFrom (Input D) (Program.eval (b := b) (k := t*k)) (Lax641446.WidthThreshold.vertical M v)) ∧
    (∀ m, sampledFrom (Input D) (pairEval (b := b) (k := t*k)) (Lax641446.ScorePathMenu.draw M m)) := by
  obtain ⟨hP,hO⟩ := Lax641446.PrimitivePrograms.primitive_seeds D room fits
  have types : ∀ i, sampledFrom (Input D) (Program.eval (b := b) (k := k)) (M.system.law i) := by rw [same]; exact hP
  have orders : ∀ i, sampledFrom (Input D) (pairEval (b := b) (k := k)) (M.system.pair i) := by rw [same]; exact hO
  have vertical (v : Lax641446.WidthThreshold.Vertical M) :
      sampledFrom (Input D) (Program.eval (b := b) (k := (M.context+1)*k)) (Lax641446.WidthThreshold.vertical M v) := by
    cases v with
    | none =>
      apply conjunctions
      intro i
      exact blend_bounded Program.eval M.system.mix M.system.law types (fun _ => by
        rw [same]
        intro i
        exact rationalField.div_mem rationalField.one_mem (natCast_mem rationalField _))
    | some s => exact conjunctions _ (fun i => types (s i))
  refine ⟨vertical,?_⟩
  intro m
  rcases m with v | ⟨o,sg⟩ | sg
  · exact mapped (vertical v) (fun x => (x,x)) (fun p => (p,p)) (fun _ => rfl)
  · exact ordered_conjs _ _ (orders o.1) (fun i => types (o.2 i))
  · exact mapped (vertical none) (fun x => (x,x)) (fun p => (p,p)) (fun _ => rfl)

/--
---
conclusion: Lax641446.PrimitivePrograms.primitive
---
The public program laws push forward to the primitive predicate and
joint endpoint laws for every bit system.
-/
theorem primitive {b k : ℕ} (D : BitSystem b) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    (∀ i, bounded (Program.eval (b := b) (k := k)) ((system D).law i)) ∧
    (∀ j, bounded (pairEval (b := b) (k := k)) ((system D).pair j)) := by
  obtain ⟨p,q⟩ := Lax641446.PrimitivePrograms.primitive_seeds D room fits
  exact ⟨fun i => forget (p i),fun j => forget (q j)⟩

/--
---
conclusion: Lax641446.PrimitivePrograms.menu
---
The conjunction programs produced for every mode have the common arity
and the specified pushforward law.
-/
theorem menu {b k : ℕ} (M : Tests b) (D : BitSystem b) (same : M.system=system D)
    (room : 8≤k) (fits : ∀ j, (D.test j).arity≤k) :
    let t := M.context+1
    (∀ v, bounded (Program.eval (b := b) (k := t*k)) (Lax641446.WidthThreshold.vertical M v)) ∧
    (∀ m, bounded (pairEval (b := b) (k := t*k)) (Lax641446.ScorePathMenu.draw M m)) := by
  obtain ⟨p,q⟩ := Lax641446.PrimitivePrograms.menu_seeds M D same room fits
  exact ⟨fun v => forget (p v),fun m => forget (q m)⟩

end
end Lax641446Proofs.PrimitivePrograms
