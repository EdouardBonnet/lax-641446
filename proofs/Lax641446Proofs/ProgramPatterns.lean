import Lax641446.ProgramPatterns
import Lax641446Proofs.ProductIndex
import Lax641446Proofs.ExtraSampler

namespace Lax641446Proofs.ProgramPatterns
open Lax641446.ScoreCells Lax641446.ScoreKeys Lax641446.GapReduction
open Lax641446.MatrixEncoding Lax641446.KeyWriters Lax641446.ProgramPatterns
open Lax641446Proofs.ArrayWriters Lax641446Proofs.FieldLoops Lax641446Proofs.ExtraSampler
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
variable {I : Type} {b k : ℕ}

/--
---
conclusion: Lax641446.ProgramPatterns.attainable
---
Set a bit to true when some occurrence of its name asks for true.
The equality conditions make this agree with all occurrences, and
absent names read false. Conversely, reading one assignment always
satisfies these conditions.
-/
theorem attainable (v : I → Program b k) (a : I → Cube k) :
    Compatible (pattern v) a ↔ ∃ w : Cube b, ∀ i, restrictBits (v i).names w=a i := by
  simp only [Compatible,pattern,decide_eq_true_eq]
  constructor
  · rintro ⟨blank,same⟩
    let w (j : Fin b) := decide (∃ p : I × Fin k, (v p.1).names p.2=some j ∧ a p.1 p.2=true)
    refine ⟨w,fun i => ?_⟩
    funext l
    cases h : (v i).names l with
    | none => simp [restrictBits,h,show a i l=false from blank (i,l) h]
    | some j =>
      simp only [restrictBits,h,Option.map_some,Option.getD_some]
      apply Bool.eq_iff_iff.mpr
      simp only [w,decide_eq_true_eq]
      constructor
      · rintro ⟨p,e,y⟩
        exact (same (i,l) p (h.trans e.symm)).trans y
      · intro y
        exact ⟨(i,l),h,y⟩
  · rintro ⟨w,h⟩
    constructor
    · intro i eq
      rw [←h]
      simp [restrictBits,eq]
    · intro i j eq
      rw [←h,←h]
      simp only [restrictBits,eq]

variable {α : Type} {c : α → BitString} {u v : α → ℕ}

theorem compare (hu : Small c u) (hv : Small c v) :
    Item c (fun x => decide (u x=v x)) := by
  apply DenseWriters.replaceItem (Item.ite (hu.eq hv) (Item.const true) (Item.const false))
  intro x
  by_cases h : u x=v x <;> simp [h]

theorem injective (b : ℕ) : Function.Injective (@name b) :=
  fun _ _ h => (finSuccEquiv b).symm.injective (Fin.ext h)

theorem itemNumber {A : Type} [Fintype A] {f : α → A} (h : Item c f) :
    Polytime c unary (fun x => (Fintype.equivFin _ (f x)).val) := by
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨g,hg,ge⟩ := MatrixEncoding.extend (Fast.write (Fintype.equivFin _) hu)
  exact MatrixEncoding.realize _ _ _ g hg (fun x => by
    simpa only [id_eq,eq,Lax641446.FieldLoops.code] using ge (c x))

/--
---
conclusion: Lax641446.ProgramPatterns.machine
---
Recover every truth table by its fixed finite index. Compare
name numbers to each other and to the absent-name number 0.
The product of the resulting fixed finite tables can itself
be indexed in polynomial time.
-/
theorem machine {I : Type} [Fintype I] {k : ℕ} {α : Type} (c : α → BitString)
    (b : α → ℕ) (v : ∀ x, I → Program (b x) k)
    (read : ∀ i, Reads c b (fun x => v x i)) :
    Polytime c unary (fun x => (Fintype.equivFin _ (pattern (v x))).val) := by
  have tests : Item c (fun x i => (v x i).test) :=
    vector fun i => LineSampler.item (F:=fun _ => []) (v:=fun x => (v x i).test) (read i).2
  have number (i : I × Fin k) := small ((read i.1).1 i.2)
  have absent : Item c (fun x => (pattern (v x)).absent) := by
    apply vector
    intro i
    apply DenseWriters.replaceItem (compare (number i) (Small.const 0))
    intro x
    have nil : @name (b x) none=0 := by
      rw [name,←finSuccEquiv_zero,Equiv.symm_apply_apply]
      rfl
    simp only [pattern,←nil,(injective (b x)).eq_iff]
  have same : Item c (fun x => (pattern (v x)).same) := by
    apply vector
    intro i
    apply vector
    intro j
    apply DenseWriters.replaceItem (compare (number i) (number j))
    intro x
    simp only [pattern,(injective (b x)).eq_iff]
  exact itemNumber (Item.bin (fun t (p : (I × Fin k → Bool) × (I × Fin k → I × Fin k → Bool)) =>
    Pattern.mk t p.1 p.2) tests (Item.bin Prod.mk absent same))

theorem call {d : α → ℕ} {input : α → BitString} (P : Lax641446.DemandWriters.Draws k)
    {n : α → ℕ} (draw : ∀ x, Fin (d x) → Program (n x) k)
    (hd : ∀ x, Lax641446.DemandWriters.Reads P (input x) (draw x))
    (src : Along c id input) (t : ∀ x, Fin (d x)) (ht : Small c (fun x => (t x).val)) :
    Reads c n (fun x => draw x (t x)) := by
  obtain ⟨u,hu,ue⟩ := src
  obtain ⟨z,hz,ze⟩ := ht
  constructor
  · intro i
    apply Small.machine
    refine ⟨_,MatrixEncoding.call1 (P.query_time i) hu hz,fun x => ?_⟩
    rw [ue,id_eq,ze,(hd x).query]
  · apply Small.machine
    refine ⟨_,MatrixEncoding.call1 P.test_time hu hz,fun x => ?_⟩
    rw [ue,id_eq,ze,(hd x).test]

end
end Lax641446Proofs.ProgramPatterns
