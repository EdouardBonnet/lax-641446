import Lax641446.LineSampler
import Lax641446Proofs.ComputedTests

namespace Lax641446Proofs.LineSampler
open Lax641446.GapReduction Lax641446.TargetWriters Lax641446.MatrixEncoding
open Lax641446.ComputedTests Lax641446.FieldQuestions Lax641446.BlockLayout
open Lax641446.TowerComputedPencil Lax641446.FormulaAddresses Lax641446.BlockIndex
open Lax641446.LineSampler Lax641446.PencilPresentation Lax641446.SpanIndex
open Lax641446.ExteriorSelection Lax641446.FourCalibration Lax641446.PrefixLaws
open Lax641446.EntropyRounding Lax641446.FiniteIndex Lax641446.ArrayWriters
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.FieldLoops
open Lax641446Proofs.FourCalibration Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.BlockIndex
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem prod {X Y : Type} [Fintype X] [Fintype Y] (hx : Nonempty X) (hy : Nonempty Y) :
    uniform (X × Y) inferInstance = joint (uniform X hx) (uniform Y hy) := by
  apply law_eq
  intro f
  simp [mean,joint,uniform,one_div,mul_comm]

variable {α : Type} {c : α → BitString} {F : α → Formula}

theorem item {I : Type} [Fintype I] [Nonempty I] {v : α → I} (h : Reads (fixed I) c F v) :
    Item c v := by
  obtain ⟨u,hu,eq⟩ := small h
  let decode (t : ℕ) := if h : t<Fintype.card I then (Fintype.equivFin I).symm ⟨t,h⟩
    else Classical.arbitrary I
  refine ⟨_,Fast.bounded (hu.mod (UnaryFn.const (Fintype.card I))) _
    (fun _ => Nat.mod_lt _ Fintype.card_pos) decode,fun x => ?_⟩
  simp [eq,fixed,decode,Nat.mod_eq_of_lt]

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}

abbrev Block (c : α → BitString) (F : α → Formula) (A : ∀ x, Space e s (F x)) :=
  Cells e c (fun x => width (F x)) (fun x => width (F x)) (fun x => table (A x))

omit [CharP K 2] in
theorem add {A B : ∀ x, Space e s (F x)} (a : Block c F A) (b : Block c F B) :
    Block c F (fun x => A x+B x) := by
  apply cells
  intro β d f src i j hi hj li lj
  apply replaceItem (Item.bin (·+·) (available a src hi hj li lj) (available b src hi hj li lj))
  intro x
  simp only [table,dif_pos (li x),dif_pos (lj x)]
  rfl

omit [CharP K 2] in
theorem plus {A B : ∀ x, Mat e s (F x)} (a : Entry c F A) (b : Entry c F B) :
    Entry c F (fun x => A x+B x) := fun i j => add (a i j) (b i j)

theorem column (D : Data e s μ) (src : Along c encodeFormula F)
    (t : ∀ x, Fin (sizeOfList e s (width (F x)))) (ht : Small c (fun x => (t x).val))
    {i : α → ℕ} (hi : Small c i) (li : ∀ x, i x<width (F x)) :
    Item c (fun x => compute e s (width (F x)) (t x) ⟨i x,li x⟩) := by
  obtain ⟨p,hp,ok⟩ := Lax641446.SystemWriters.pencil e s D.pos D.size D.room
  obtain ⟨u,hu,eu⟩ := src
  obtain ⟨v,hv,ev⟩ := ht
  obtain ⟨w,hw,ew⟩ := hi
  exact ⟨_,SpanWriters.access hp hu hv hw,fun x => by
    rw [eu,ev,ew]
    exact ok _ (t x) ⟨i x,li x⟩⟩

def dir (D : Data e s μ) (F : Formula) (z : Seed e s F) : Mat e s F :=
  layout (pencil D F) (Lax641446.RankWalk.rankOne _ z.2.1 z.2.2.2 z.2.2.1)

theorem scaled (D : Data e s μ) (src : Polytime c encodeFormula F)
    (z : ∀ x, Seed e s (F x)) (ht : Small c (fun x => (z x).2.1.val))
    (hv : Item c (fun x => (z x).2.2)) (a : K) :
    Entry c F (fun x => a • dir D (F x) (z x)) := by
  intro r l
  apply cells
  intro β d f h i j hi hj li lj
  have input := (SpanIndex.along src).trans h
  have ci := column D input (fun x => (z (f x)).2.1) (ht.pull h) hi li
  have cj := column D input (fun x => (z (f x)).2.1) (ht.pull h) hj lj
  apply replaceItem (Item.bin (fun v b => a * ((v.2 (number r)*v.1 (number l))*b))
    (hv.pull h) (Item.bin (·*·) ci cj))
  intro x
  simp only [table,dif_pos (li x),dif_pos (lj x)]
  rfl

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
def index (D : Data e s μ) (F : Formula) (z : Seed e s F) : Fin (test D F).seeds :=
  @Fintype.equivFin _ (instFintypeProd (Mat e s F) (Mat e s F)) (z.1,dir D F z)

theorem law (D : Data e s μ) (F : Formula) [Nonempty (Fin (sizeOfList e s (width F)))] :
    mapLaw (uniform (Seed e s F) inferInstance) (index D F) = (test D F).law := by
  apply law_eq
  intro f
  let : Fintype (Mat e s F × Mat e s F) := instFintypeProd _ _
  change mean _ _ = mean (mapLaw (joint (uniform (Mat e s F) inferInstance)
    (Lax641446.RankWalk.sampledLaw (compute e s (width F)) (D.nonempty F) (show _ ≃ₗ[K] Mat e s F from layout (pencil D F))))
    (@Fintype.equivFin _ (instFintypeProd (Mat e s F) (Mat e s F)))) _
  simp only [Seed,Coeff,prod (inferInstance : Nonempty (Mat e s F)) (inferInstance : Nonempty
    (Fin (sizeOfList e s (width F)) × Coeff K)),prod (D.nonempty F) (inferInstance : Nonempty (Coeff K)),
    prod (inferInstance : Nonempty (Lax641446.RankWalk.Vec K (Fintype.card Groups)))
      (inferInstance : Nonempty (Lax641446.RankWalk.Vec K (Fintype.card Groups))),
    Lax641446.RankWalk.sampledLaw,mean_map,mean_joint]
  rfl

theorem position (D : Data e s μ) (F : Formula) (z : Seed e s F)
    (i : Fin (slots K)) :
    Lax641446.UniformPrograms.indices (test D F) rfl (index D F z) i =
      let a := (Fintype.equivFin (Fin (Fintype.card K) × Kˣ)).symm i
      (D.index.position.num F (z.1+(Fintype.equivFin K).symm a.1 • dir D F z,a.2)).val := by
  let ix := @Fintype.equivFin _ (instFintypeProd (Mat e s F) (Mat e s F))
  let a := (Fintype.equivFin (Fin (Fintype.card K) × Kˣ)).symm i
  let A := ix.symm (ix (z.1,dir D F z))
  change (D.index.position.num F (A.1+(Fintype.equivFin K).symm a.1 • A.2,a.2)).val = _
  simp only [A,Equiv.symm_apply_apply]
  rfl

/--
---
conclusion: Lax641446.LineSampler.sampler
---
A uniform product index supplies the matrix of blocks, one column
and the two coefficient vectors. The column reader gives both
factors in each outer product entry. Multiply by the coefficients
and the time, add the origin, and number the resulting masked
position. The truth table is independent of the seed and formula.
-/
theorem sampler (D : Data e s μ) :
    ∃ P : Lax641446.DemandWriters.Draws (slots K), ∀ F, Sampled P (encodeFormula F) (test D F) := by
  let : ∀ F, Nonempty (Fin (sizeOfList e s (width F))) := D.nonempty
  let : ∀ F, Fintype (Seed e s F) := fun F => inferInstanceAs (Fintype (Seed e s F))
  let : ∀ F, Nonempty (Seed e s F) := fun F => inferInstanceAs (Nonempty (Seed e s F))
  let T : Code (fun F => Fin (sizeOfList e s (width F))) := ⟨_,ComputedTests.count D,fun _ => Equiv.refl _⟩
  obtain ⟨hc,cr⟩ := Lax641446.FiniteIndex.two T (fixed (Coeff K))
  let V := pair T (fixed (Coeff K)) hc
  obtain ⟨hz,zr⟩ := Lax641446.FiniteIndex.two D.index.base V
  let Z : Code (Seed e s) := pair D.index.base V hz
  refine Lax641446.UniformPrograms.sampler Z _ (ComputedTests.size D) (test D) (slots K)
    (fun _ => rfl) (index D) (fun F => law D F) ?_
  intro α c F src z hz
  obtain ⟨ho,hv⟩ := (zr c F src z).mp hz
  obtain ⟨ht,hw⟩ := (cr c F src (fun x => (z x).2)).mp hv
  have origin := (D.index.read c F src _).mp ho
  constructor
  · intro i
    let a := (Fintype.equivFin (Fin (Fintype.card K) × Kˣ)).symm i
    have h := scaled D src z (small ht) (item hw) ((Fintype.equivFin K).symm a.1)
    apply Small.machine
    apply FiniteIndex.change (small (D.index.mask c F src _ a.2 (plus origin h)))
    intro x
    exact (position D (F x) (z x) i).symm
  · apply Small.machine
    let F₀ : Formula := []
    let z₀ : Seed e s F₀ := Classical.arbitrary _
    exact Small.const (Lax641446.UniformPrograms.acceptance (test D F₀) rfl (index D F₀ z₀))

end
end Lax641446Proofs.LineSampler
