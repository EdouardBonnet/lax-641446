import Lax641446.ParamIndex
import Lax641446Proofs.ExpressionReaders

namespace Lax641446Proofs.ParamIndex
open Lax641446.GapReduction Lax641446.FiniteIndex Lax641446.MatrixQuestions
open Lax641446.ComputedTests Lax641446.ExpressionReaders Lax641446.BlockLayout
open Lax641446.AddressReaders Lax641446.SpanIndex Lax641446.BlockIndex
open Lax641446Proofs.BlockIndex
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K}

abbrev Free := {p : Groups × Groups // p ≠ (addr 0,addr 0)}

def omitZero (e : Fin q ≃ K) (s : ℕ) (F : Formula) :
    Param e s F .invariance ≃ (Free → Space e s F) where
  toFun v p := v.val p.val.1 p.val.2
  invFun w := ⟨fun i j => if h : (i,j)=(addr 0,addr 0) then 0 else w ⟨(i,j),h⟩,by simp⟩
  left_inv v := by
    apply Subtype.ext
    funext i j
    dsimp only
    split
    next h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact v.property.symm
    rfl
  right_inv w := by
    funext p
    simp only [dif_neg p.property]

omit [Fintype K] in
theorem banks (S : Coding e s) :
    ∃ C : Code (Bank e s), ∀ {α : Type} (c : α → BitString) (F : α → Formula),
      Polytime c encodeFormula F → ∀ v : ∀ x, Bank e s (F x),
        Reads C c F v → BankReads c F v := by
  let B : Code (fun F => Space e s F) := ⟨S.size,S.count,S.label⟩
  obtain ⟨hc,cols⟩ := Lax641446.FiniteIndex.many (Fin 3) B
  let V := tuple (I:=Fin 3) B hc
  obtain ⟨hr,rows⟩ := Lax641446.FiniteIndex.many (Fin 3) V
  refine ⟨tuple (I:=Fin 3) V hr,?_⟩
  intro α c F src v h i j
  have row := (rows c F src v).mp h i
  have col := (cols c F src _).mp row j
  exact (S.reads c F src _).mp col

theorem invariant (S : Coding e s) :
    ∃ C : Code (fun F => Param e s F .invariance), ∀ {α : Type} (c : α → BitString)
      (F : α → Formula), Polytime c encodeFormula F → ∀ v : ∀ x, Param e s (F x) .invariance,
        Reads C c F v → Entry c F (fun x => (v x).val) := by
  let B : Code (fun F => Space e s F) := ⟨S.size,S.count,S.label⟩
  obtain ⟨hf,free⟩ := Lax641446.FiniteIndex.many Free B
  let V := tuple (I:=Free) B hf
  refine ⟨⟨V.count,V.time,fun F => (omitZero e s F).trans (V.num F)⟩,?_⟩
  intro α c F src v h i j
  by_cases eq : (i,j)=(addr 0,addr 0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp only [fun x => (v x).property]
    exact AddressReaders.zero
  · have hv := (free c F src (fun x => omitZero e s (F x) (v x))).mp h ⟨(i,j),eq⟩
    exact (S.reads c F src _).mp hv

/--
---
conclusion: Lax641446.ParamIndex.build
---
Read a bank as a tuple of 3 rows of 3 blocks. Two such readings
give the additive parameters. For invariance, restriction to the
remaining coordinates is a bijection because the omitted block
is prescribed. Number this tuple and restore the zero block.
-/
theorem build {K : Type} [Field K] [Fintype K] [CharP K 2] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}
    (D : Data e s μ) (t : Kind K) :
    ∃ C : Code (fun F => Param e s F t), ∀ {α : Type} (c : α → BitString)
      (F : α → Formula), Polytime c encodeFormula F → ∀ v : ∀ x, Param e s (F x) t,
        Reads C c F v → Read c F e s t v := by
  obtain ⟨S⟩ := Lax641446.SpanIndex.build e s D.pos D.size D.room
  obtain ⟨C,read⟩ := banks S
  cases t with
  | clause _ => exact ⟨fixed Unit,fun _ _ _ _ _ => trivial⟩
  | invariance => exact invariant S
  | homogeneous _ _ _ => exact ⟨C,fun c F src v h => read c F src v h⟩
  | additive _ _ =>
    obtain ⟨hp,both⟩ := Lax641446.FiniteIndex.two C C
    refine ⟨pair C C hp,?_⟩
    intro α c F src v h
    obtain ⟨l,r⟩ := (both c F src v).mp h
    exact ⟨read c F src _ l,read c F src _ r⟩

end
end Lax641446Proofs.ParamIndex
