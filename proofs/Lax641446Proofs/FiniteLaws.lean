import Lax641446.FiniteLaws
import Lax641446Proofs.HistoryKernel

namespace Lax641446Proofs.FiniteLaws
open MeasureTheory Lax641446.GapReduction Lax641446.RoundedScores Lax641446.ScoreKeys
open Lax641446.UniformComparison Lax641446.ProgramBank Lax641446.ProgramPatterns
open Lax641446.ScoreWriters Lax641446.FundedHistory Lax641446.FormulaSchedule
open Lax641446.ComparisonTemplates Lax641446.HistoryKernel Lax641446.ScoreCells
open scoped Classical
noncomputable section
open Lax641446.FiniteLaws
set_option backward.isDefEq.respectTransparency false

open Lax641446.NamedComparison
variable {L : Type} {d e k a : ℕ}

/--
---
conclusion: Lax641446.FiniteLaws.partners
---
Attainability is expressed entirely in terms of the common pattern.
Transfer a full answer array in each direction.
-/
theorem partners (v : L → Program d k) (u : L → Program e k) (same : pattern v=pattern u) :
    (∀ w, ∃ x, Match v u w x) ∧ (∀ x, ∃ w, Match v u w x) := by
  constructor
  · intro w
    let a := fun i => restrictBits (v i).names w
    have ok := (Lax641446.ProgramPatterns.attainable v a).2 ⟨w,fun _ => rfl⟩
    rw [same] at ok
    obtain ⟨x,h⟩ := (Lax641446.ProgramPatterns.attainable u a).1 ok
    exact ⟨x,fun i => (h i).symm⟩
  · intro x
    let a := fun i => restrictBits (u i).names x
    have ok := (Lax641446.ProgramPatterns.attainable u a).2 ⟨x,fun _ => rfl⟩
    rw [←same] at ok
    exact (Lax641446.ProgramPatterns.attainable v a).1 ok

variable [Fintype L]

theorem flatten (v : L → Program d k) (u : L → Program e k)
    (fit : Fintype.card (L × Fin k)≤a) (w : Cube d) (x : Cube e) (h : Match v u w x) :
    restrictBits (names v fit) w=restrictBits (names u fit) x := by
  funext i
  by_cases hi : i.val<Fintype.card (L × Fin k)
  · let j : Fin (Fintype.card (L × Fin k)) := ⟨i.val,hi⟩
    obtain ⟨⟨l,t⟩,eq⟩ := (Fintype.equivFin (L × Fin k)).surjective j
    have e : (Fintype.equivFin (L × Fin k) (l,t)).castLE fit=i := by rw [eq]; rfl
    rw [←e,Lax641446.ProgramBank.rows,Lax641446.ProgramBank.rows,h l]
  · simp only [restrictBits,names,dif_neg hi]; rfl

theorem transfer (v : L → Program d k) (u : L → Program e k)
    (same : pattern v=pattern u) (fit : Fintype.card (L × Fin k)≤a) (w : Cube d) :
    Match v u w (assignment (names u fit) (restrictBits (names v fit) w)) := by
  obtain ⟨x,hx⟩ := (Lax641446.FiniteLaws.partners v u same).1 w
  have ex : ∃ x, restrictBits (names u fit) x=restrictBits (names v fit) w :=
    ⟨x,(flatten _ _ fit w x hx).symm⟩
  rw [assignment,dif_pos ex]
  intro i
  funext l
  rw [←Lax641446.ProgramBank.rows v fit,←Lax641446.ProgramBank.rows u fit,ex.choose_spec]

abbrev Vec (a : ℕ) := Fin (Fintype.card (Rows a)) → ℝ

def vector (l : Names d a) (s : Score d × Score d) : Vec a :=
  fun i =>
    let r := (Fintype.equivFin (Rows a)).symm i
    (if r.1 then s.2 else s.1) (assignment l r.2)

def read (l : Names d a) (x : Vec a) (side : Bool) (w : Cube d) : ℝ :=
  x (Fintype.equivFin (Rows a) (side,restrictBits l w))

theorem measurable_vector (l : Names d a) : Measurable (vector l) := by
  refine measurable_pi_lambda _ fun i => ?_
  dsimp only [vector]
  split
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

theorem measurable_read (l : Names d a) (side : Bool) :
    Measurable (fun x => read l x side) :=
  measurable_pi_lambda _ fun _w => measurable_pi_apply _

variable {I : Type} {b : Formula → ℕ}

theorem table [Fintype I] (M : Menu I b k) (J : Type) [Fintype J]
    (K : Family M J) (ok : Invariant M J K) (fit : Fintype.card (Slots J I × Fin k)≤a)
    (p : Pattern (Slots J I) k) :
    ∃ μ : Measure (Vec a), IsFiniteMeasure μ ∧
      ∀ F z, pattern (programs M J F z)=p → ∀ g, Test g →
        K F z g=∫ x, g (read (names (programs M J F z) fit) x false)
          (read (names (programs M J F z) fit) x true) ∂μ := by
  by_cases hit : ∃ F z, pattern (programs M J F z)=p
  · obtain ⟨F',z',ep⟩ := hit
    obtain ⟨μ,hμ,eq⟩ := ok.finite F' z'
    let u := programs M J F' z'
    let l := names u fit
    refine ⟨μ.map (vector l),inferInstance,?_⟩
    intro F z hp g mg
    let v := programs M J F z
    let l' := names v fit
    have same : pattern v=pattern u := hp.trans ep.symm
    have m : Measurable (fun x => g (read l' x false) (read l' x true)) :=
      mg.1.comp ((measurable_read l' false).prodMk (measurable_read l' true))
    rw [integral_map (measurable_vector l).aemeasurable m.aestronglyMeasurable]
    let h := fun s t => g (read l' (vector l (s,t)) false) (read l' (vector l (s,t)) true)
    have mh : Test h := by
      obtain ⟨B,bd⟩ := mg.2
      exact ⟨m.comp (measurable_vector l),B,fun _ _ => bd _ _⟩
    refine (ok.congr F z F' z' same g h mg mh ?_).trans (eq h mh)
    intro s t s' t' rs rt
    have hs : s=read l' (vector l (s',t')) false := by
      funext w
      simp only [read,vector,Equiv.symm_apply_apply,Bool.false_eq_true,↓reduceIte]
      exact rs _ _ (transfer v u same fit w)
    have ht : t=read l' (vector l (s',t')) true := by
      funext w
      simp only [read,vector,Equiv.symm_apply_apply,↓reduceIte]
      exact rt _ _ (transfer v u same fit w)
    exact congrArg₂ g hs ht
  · exact ⟨0,inferInstance,fun F z e => (hit ⟨F,z,e⟩).elim⟩

/--
---
conclusion: Lax641446.FiniteLaws.numerical
---
Choose one realizing draw for each attainable pattern. Record both
scores on a representative assignment for every attainable row.
Testing these vectors recovers all the conditional integrals.
-/
theorem numerical [Fintype I] (M : Menu I b k) (J : Type) [Fintype J]
    (K : Family M J) (ok : Invariant M J K) {a : ℕ}
    (fit : Fintype.card (Slots J I × Fin k)≤a) :
    ∃ N, ∀ F g, Test g → mean M J K F g=average M J fit N F g := by
  choose μ hm eq using table M J K ok fit
  let N : Numerical (Pattern (Slots J I) k) a :=
    ⟨Fintype.card (Rows a),μ,hm,fun _ side x row => x (Fintype.equivFin _ (side,row)),
      fun _ _ _ => measurable_pi_apply _⟩
  refine ⟨N,?_⟩
  intro F g mg
  unfold mean Lax641446.HistoryKernel.average
  refine Finset.sum_congr rfl fun z _ => congrArg (fun r : ℝ => (1/(Fintype.card (Seed M J F):ℝ))*r) ?_
  exact eq _ F z rfl g mg

/--
---
conclusion: Lax641446.FiniteLaws.represents
---
Take enough coordinates for the full program array and the old grid.
The numerical table gives a comparison representation at this arity.
-/
theorem represents [Fintype I] {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}
    (V : Verified H E) (M : Menu I (fun F => (E F).bits) A.common.queries)
    (J : Type) [Fintype J] (K : Family M J) (ok : Invariant M J K)
    (eq : ∀ F g, Test g → (V.scheme F).raw g=mean M J K F g) : Represents V M := by
  let a := V.a+Fintype.card (Slots J I × Fin A.common.queries)
  have fit : Fintype.card (Slots J I × Fin A.common.queries)≤a := Nat.le_add_left _ _
  obtain ⟨N,hN⟩ := Lax641446.FiniteLaws.numerical M J K ok fit
  exact ⟨J,_,a,Nat.le_add_right _ _,fit,N,fun F g mg bg =>
    (eq F g ⟨mg,bg⟩).trans (hN F g ⟨mg,bg⟩)⟩

end
end Lax641446Proofs.FiniteLaws
