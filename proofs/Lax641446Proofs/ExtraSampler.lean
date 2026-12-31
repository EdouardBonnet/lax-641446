import Lax641446.ExtraSampler
import Lax641446Proofs.ParamIndex

namespace Lax641446Proofs.ExtraSampler
open Lax641446.GapReduction Lax641446.TargetWriters Lax641446.MatrixEncoding
open Lax641446.ComputedTests Lax641446.FieldQuestions Lax641446.BlockIndex
open Lax641446.TowerComputedPencil Lax641446.FormulaAddresses
open Lax641446.ExpressionReaders Lax641446.MatrixQuestions Lax641446.ExtraSampler
open Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.ScoreKeys
open Lax641446.FiniteIndex Lax641446.QueryLists Lax641446.UniformPrograms
open Lax641446Proofs.ArrayWriters Lax641446Proofs.FieldLoops
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem vector {α I J : Type} [Fintype I] {c : α → BitString} {v : α → I → J}
    (h : ∀ i, Item c (fun x => v x i)) : Item c v := by
  choose g fast eq using h
  refine ⟨fun z i => g i z,?_,fun x => funext fun i => eq i x⟩
  intro w
  have bad := exists_fin Finset.univ (fun i => (fast i (w i)).not)
  exact bad.not.of_iff (fun z => by simp [funext_iff])

theorem code {α : Type} {k : ℕ} {c : α → BitString} {v : α → Cube k → Bool}
    (h : ∀ i, Item c (fun x => v x i)) :
    Polytime c unary (fun x => Lax641446.DemandWriters.code (v x)) := by
  obtain ⟨u,hu,eq⟩ := vector h
  obtain ⟨g,hg,ge⟩ := MatrixEncoding.extend (Fast.write (Fintype.equivFin _) hu)
  exact MatrixEncoding.realize _ _ _ g hg (fun x => by
    simpa only [id_eq,eq,Lax641446.FieldLoops.code,Lax641446.DemandWriters.code] using ge (c x))

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}

def index (D : Data e s μ) (t : Kind K) (F : Formula) (z : Seed e s t F) :
    Fin (test D t F).seeds := Fintype.equivFin (Seed e s t F) z

theorem law (D : Data e s μ) (t : Kind K) (F : Formula) :
    mapLaw (uniform (Seed e s t F) inferInstance) (index D t F) = (test D t F).law := by
  rw [LineSampler.prod (inferInstance : Nonempty (Param e s F t)) (inferInstance : Nonempty (Mat e s F))]
  rfl

theorem position (D : Data e s μ) (t : Kind K) (F : Formula) (z : Seed e s t F)
    (i : Fin (slots K)) :
    indices (test D t F) rfl (index D t F z) i =
      let a := (Fintype.equivFin (Fin 22 × Kˣ)).symm i
      (D.index.position.num F ((expr D F t z.1).padded a.1 z.2,a.2)).val := by
  let ix := Fintype.equivFin (Seed e s t F)
  let a := (Fintype.equivFin (Fin 22 × Kˣ)).symm i
  let u := ix.symm (ix z)
  change (D.index.position.num F ((expr D F t u.1).padded a.1 u.2,a.2)).val = _
  simp only [u,Equiv.symm_apply_apply]
  rfl

def answers (K : Type) [Field K] [Fintype K] (v : Cube (slots K)) (i : Fin 22) (m : Kˣ) :=
  v (Fintype.equivFin (Fin 22 × Kˣ) (i,m))

theorem passes (D : Data e s μ) (t : Kind K) (F : Formula) (z : Seed e s t F)
    (v : Cube (slots K)) :
    (test D t F).passes (index D t F z) v =
      decide ((∀ i, ∃ y, word D.bit y = answers K v i) ∧
        (expr D F t z.1).result z.2 (takeAnswer (present D F) 22
          (fun i => decode D.bit (answers K v i))) = 0) := by
  let ix := Fintype.equivFin (Seed e s t F)
  let u := ix.symm (ix z)
  change decide ((∀ i, ∃ y, word D.bit y = answers K v i) ∧
        (expr D F t u.1).result u.2 (takeAnswer (present D F) 22
          (fun i => decode D.bit (answers K v i))) = 0) = _
  exact congrArg (fun p : Seed e s t F => decide ((∀ i, ∃ y, word D.bit y = answers K v i) ∧
    (expr D F t p.1).result p.2 (takeAnswer (present D F) 22
      (fun i => decode D.bit (answers K v i))) = 0)) (ix.symm_apply_apply z)

/--
---
conclusion: Lax641446.ExtraSampler.sampler
---
Use the product of the parameter numbering and the base numbering.
All queries refer to this same seed. For each fixed Boolean answer
vector, the mask checks and decoded answers are constant. Test the
computed field result against zero. Numbering the finite truth table
completes the sampler.
-/
theorem sampler (D : Data e s μ) (t : Kind K) :
    ∃ P : Lax641446.DemandWriters.Draws (slots K), ∀ F, Sampled P (encodeFormula F) (test D t F) := by
  let : ∀ F, Fintype (Seed e s t F) := fun F => inferInstanceAs (Fintype (Seed e s t F))
  let : ∀ F, Nonempty (Seed e s t F) := fun F => inferInstanceAs (Nonempty (Seed e s t F))
  obtain ⟨C,read⟩ := Lax641446.ParamIndex.build D t
  obtain ⟨hp,both⟩ := Lax641446.FiniteIndex.two C D.index.base
  let Z : Code (Seed e s t) := pair C D.index.base hp
  refine Lax641446.UniformPrograms.sampler Z _ (ComputedTests.size D) (test D t) (slots K)
    (fun _ => rfl) (index D t) (law D t) ?_
  intro α c F src z hz
  obtain ⟨hv,ha⟩ := (both c F src z).mp hz
  obtain ⟨query,eval⟩ := Lax641446.ExpressionReaders.compile D c F src t _ (read c F src _ hv) _
    ((D.index.read c F src _).mp ha)
  constructor
  · intro i
    let a := (Fintype.equivFin (Fin 22 × Kˣ)).symm i
    apply Small.machine
    apply FiniteIndex.change (small (D.index.mask c F src _ a.2 (query a.1)))
    intro x
    exact (position D t (F x) (z x) i).symm
  · apply code (α:=α) (k:=slots K) (c:=c) (v:=fun x => (test D t (F x)).passes (index D t (F x) (z x)))
    intro v
    have y := ExpressionReaders.readItem (eval (fun i => decode D.bit (answers K v i)))
    apply DenseWriters.replaceItem (Item.bin
      (fun b _ => decide ((∀ i, ∃ y, word D.bit y = answers K v i) ∧ b=0)) y (Item.const ()))
    intro x
    exact (passes D t (F x) (z x) v).symm

end
end Lax641446Proofs.ExtraSampler
