import Lax641446.QuestionWriters
import Lax641446Proofs.TargetWriters

namespace Lax641446Proofs.QuestionWriters
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.DemandWriters
open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.FourCalibration
open Lax641446.EntropyRounding Lax641446.TargetWriters Lax641446.DemandTemplate Lax641446.QuestionWriters
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open Lax641446.TableWriters Lax641446.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k l b d : ℕ} {Y A : Type} [Fintype Y] [Fintype A]

private def rule (room : k≤l) (f : A → Cube k → Bool) (a : A) : Rule k l where
  names j := if h : j.val < k then some ⟨j,h⟩ else none
  test _ w := f a (fun i => w (i.castLE room))

omit [Fintype Y] [Fintype A] in
private theorem run_rule (room : k≤l) (r : Y → Fin k → Fin b) (f : A → Cube k → Bool)
    (a : A) (y : Y) :
    ((rule room f a).apply (listProgram (r y))).eval = response r f (y,a) := by
  funext w
  simp [Program.eval,Rule.apply,rule,listProgram,restrictBits,response]

/--
---
conclusion: Lax641446.QuestionWriters.endpoints
---
Attach the same uniform finite target on both sides. The padded
programs answer the original queries in order, so each target
produces the prescribed pair of predicates on every assignment.
-/
theorem endpoints [Nonempty A] (D : Draws k) (room : k≤l) (f g : A → Cube k → Bool) :
    ∃ P Q : Draws l, ∀ {b : ℕ} {Y : Type} [Fintype Y] (L : Law Y)
      (r : Y → Fin k → Fin b) (x : BitString), Questions D x L r →
      Joint P Q x (mapLaw (joint L (uniform A inferInstance)) (fun p => (response r f p,response r g p))) := by
  obtain ⟨P,hP⟩ := Lax641446.TargetWriters.transform D (rule room f)
  obtain ⟨Q,hQ⟩ := Lax641446.TargetWriters.transform D (rule room g)
  refine ⟨P,Q,?_⟩
  rintro b Y _ L r x ⟨d,hd,e,h,read⟩
  refine ⟨_,Nat.mul_pos hd Fintype.card_pos,_,_,hP _ _ read,hQ _ _ read,?_⟩
  rw [← h,←TargetWriters.uniform_joint hd e]
  apply congrArg (mapLaw _)
  funext s
  exact Prod.ext (run_rule room r f _ _) (run_rule room r g _ _)

private theorem copies (hd : 0<d) (e : Fin d → Y) :
    mapLaw (uniform (Fin (d*d)) ⟨⟨0,Nat.mul_pos hd hd⟩⟩)
      (fun s => let p := finProdFinEquiv.symm s
                (e p.1,e p.2)) =
    joint (mapLaw (uniform (Fin d) ⟨⟨0,hd⟩⟩) e) (mapLaw (uniform (Fin d) ⟨⟨0,hd⟩⟩) e) := by
  apply law_eq
  intro f
  rw [mean_map,mean_joint,mean_map]
  simp only [mean_map]
  let g (p : Fin d × Fin d) := 1/(↑(d*d):ℝ) * f (e p.1,e p.2)
  simp only [mean,uniform,Fintype.card_fin]
  refine (finProdFinEquiv.symm.sum_comp g).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [g,Nat.cast_mul,one_div,mul_inv,mul_assoc,Finset.mul_sum]

/--
---
conclusion: Lax641446.QuestionWriters.independent
---
Use the quotient and remainder of a uniform seed modulo the original
count. Concatenation reads all queries of the first draw followed by
those of the second. The product law follows by summing over both digits.
-/
theorem independent (D : Draws k) :
    ∃ P : Draws (k+k), ∀ {b : ℕ} {Y : Type} [Fintype Y] (L : Law Y) (r : Y → Fin k → Fin b)
      (x : BitString), Questions D x L r →
      Questions P x (joint L L) (fun v => Fin.append (r v.1) (r v.2)) := by
  let P : Draws (k+k) := {
    bits := D.bits
    count := fun x => D.count x * D.count x
    query := fun x s => Fin.append (D.query x (s/D.count x)) (D.query x (s%D.count x))
    test := fun _ _ => code (fun _ : Cube (k+k) => false)
    bits_time := D.bits_time
    count_time := machine_of_unary ((unary_of_machine D.count_time).mul (unary_of_machine D.count_time))
    query_time := by
      intro i
      apply indexed_one
      intro x s hx hs
      have hn := (unary_of_machine D.count_time).comp hx
      cases i using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact call1 (D.query_time j) hx (hs.div hn)
      | right j =>
        simp only [Fin.append_right]
        exact call1 (D.query_time j) hx (hs.mod hn)
    test_time := by
      apply indexed_one
      intros
      exact UnaryFn.const _ }
  refine ⟨P,?_⟩
  rintro b Y _ L r x ⟨d,hd,e,h,read⟩
  subst L
  refine ⟨_,Nat.mul_pos hd hd,_,copies hd e,read.bits,congrArg (fun z => z*z) read.count,?_,fun _ => rfl⟩
  intro s i
  change Fin.append (D.query x (s.val/D.count x)) (D.query x (s.val%D.count x)) i = _
  rw [read.count]
  let p : Fin d × Fin d := finProdFinEquiv.symm s
  change Fin.append (D.query x p.1) (D.query x p.2) i =
    Lax641446.KeyWriters.name (some (Fin.append (r (e p.1)) (r (e p.2)) i))
  cases i using Fin.addCases with
  | left j => simp only [Fin.append_left]; exact read.query p.1 j
  | right j => simp only [Fin.append_right]; exact read.query p.2 j

/--
---
conclusion: Lax641446.QuestionWriters.indices
---
The bit count serves as the seed count for sampling a literal
position. Adding 1 to the seed reserves 0 for padding.
-/
theorem indices (D : Draws k) :
    ∃ P : Draws 1, ∀ (x : BitString) (b : ℕ) (hb : 0<b), D.bits x = b →
      Questions P x (uniform (Fin b) ⟨⟨0,hb⟩⟩) (fun i _ => i) := by
  let P : Draws 1 := {
    bits := D.bits
    count := D.bits
    query := fun _ s _ => s+1
    test := fun _ _ => code (fun _ : Cube 1 => false)
    bits_time := D.bits_time
    count_time := D.bits_time
    query_time := by
      intro i
      apply indexed_one
      intro x s hx hs
      exact hs.add (UnaryFn.const 1)
    test_time := by
      apply indexed_one
      intros
      exact UnaryFn.const _ }
  refine ⟨P,fun x b hb h => ⟨b,hb,id,?_,h,h,?_,fun _ => rfl⟩⟩
  · apply law_eq
    intro f
    rw [mean_map]
    rfl
  · intro s i
    change s.val+1=Lax641446.KeyWriters.name (some s)
    rw [Lax641446.KeyWriters.name,←finSuccEquiv_succ,Equiv.symm_apply_apply]
    rfl

end
end Lax641446Proofs.QuestionWriters
