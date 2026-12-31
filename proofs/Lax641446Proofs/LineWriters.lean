import Lax641446.LineWriters
import Lax641446Proofs.FreshWriters

namespace Lax641446Proofs.LineWriters
open Lax641446.GapReduction Lax641446.DemandWriters Lax641446.QuestionWriters
open Lax641446.MaskedParity Lax641446.TargetWriters Lax641446.FieldQuestions
open Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.LineWriters
open Lax641446.ExteriorSelection Lax641446.EntropyRounding
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {b : ℕ}

private theorem swap3 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (A : Law X) (B : Law Y) (C : Law Z) (f : X → Y → Z → ℝ) :
    mean A (fun x => mean B (fun y => mean C (f x y))) =
    mean C (fun z => mean B (fun y => mean A (fun x => f x y z))) := by
  rw [mean_swap A B (fun x y => mean C (f x y))]
  simp only [mean_swap A C]
  rw [mean_swap B C]

private theorem prod {X Y : Type} [Fintype X] [Fintype Y] (hx : Nonempty X) (hy : Nonempty Y) :
    uniform (X × Y) inferInstance = joint (uniform X hx) (uniform Y hy) := by
  apply law_eq
  intro f
  simp [mean,joint,uniform,one_div,mul_comm]

private theorem fin {X : Type} [Fintype X] (hx : Nonempty X) (f : Fin (Fintype.card X) → ℝ) :
    mean (uniform _ ⟨⟨0,Fintype.card_pos⟩⟩) f =
      mean (uniform X hx) (fun x => f (Fintype.equivFin X x)) := by
  simp only [mean,uniform,Fintype.card_fin]
  exact ((Fintype.equivFin X).sum_comp (fun i => 1/(Fintype.card X:ℝ)*f i)).symm

/--
---
conclusion: Lax641446.LineWriters.law
---
The line seed gives an independent uniform origin and sampled
direction. The new uniform digit gives the four times and mask.
Permuting these independent coordinates gives the parity law
with its original numbering of seeds.
-/
theorem law (P : Presentation b) :
    mapLaw (joint (lineTest P).law (uniform _ ⟨⟨0,(layout P).pos⟩⟩)) (seed P) = P.four.law := by
  let := P.fourTimes
  apply law_eq
  intro f
  simp only [lineTest,Presentation.four,Presentation.raw,layout,mean_map,mean_joint,
    fin (X:=Times P.K × P.Kˣ) inferInstance,prod P.fourTimes (inferInstance : Nonempty P.Kˣ),
    prod (inferInstance : Nonempty P.space) (inferInstance : Nonempty P.Kˣ),seed,Equiv.symm_apply_apply]
  exact swap3 (uniform P.space inferInstance) P.directions (uniform _ P.fourTimes)
    (fun x h t => mean (uniform P.Kˣ inferInstance)
      (fun a => f (Fintype.equivFin P.Seed ((t,h),(x,a)))))

private def rule (L : Layout) (j : Fin L.count) : Rule L.slots 4 :=
  ⟨fun i => some (L.select j i),fun _ _ => false⟩

private theorem select_eq (P : Presentation b) (ℓ : P.K →+ ZMod 2)
    (e : Fin (lineTest P).seeds) (j : Fin (layout P).count) :
    (rule (layout P) j).apply (raw (binary P ℓ (lineTest P)) e) =
      listProgram (P.four.query (seed P (e,j))) := by
  unfold Rule.apply listProgram
  congr 1
  funext i
  simp [rule,layout,raw,binary,lineTest,Presentation.four,seed,Presentation.position]

/--
---
conclusion: Lax641446.LineWriters.project
---
The selector reads the coordinate for the chosen time and the
common mask multiplied by its inverse interpolation denominator.
Only the finite field layout enters this extra lookup. The law
of the existing line sampler may use repeated seeds.
-/
theorem project (L : Layout) (D : Draws L.slots) :
    ∃ Q : Draws 4, ∀ {b : ℕ} (P : Presentation b) (ℓ : P.K →+ ZMod 2) (x : BitString),
      layout P=L → Sampled D x (binary P ℓ (lineTest P)) →
      Lax641446.QuestionWriters.Questions Q x P.four.law P.four.query := by
  obtain ⟨Q,hQ⟩ := Lax641446.TargetWriters.transform D (rule L)
  refine ⟨Q,?_⟩
  rintro b P ℓ x rfl ⟨ar,d,hd,e,h,read⟩
  let := (show Nonempty (Fin (layout P).count) from ⟨⟨0,(layout P).pos⟩⟩)
  have eq := TargetWriters.uniform_joint hd e (seed P)
  change mapLaw _ e = (lineTest P).law at h
  rw [h,Lax641446.LineWriters.law] at eq
  refine ⟨_,Nat.mul_pos hd Fintype.card_pos,_,eq,?_⟩
  have r : Reads D x (fun s => raw (binary P ℓ (lineTest P)) (e s)) := read
  refine Eq.mp (congrArg (Reads Q x) ?_) (hQ _ _ r)
  exact funext fun _ => select_eq P ℓ _ _

end
end Lax641446Proofs.LineWriters
